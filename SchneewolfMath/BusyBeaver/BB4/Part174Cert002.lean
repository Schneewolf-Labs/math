import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c283M : Machine 4 := unpackMachine4 9375045577
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0fcc3f00cf0e03383033cc80f130c8f3c00c0c3c00c4c0e
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 9503045217
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0303c403000c4c32
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 9567093217
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303bc03003c00d00c003103c4c32
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 9567173217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00f4c323cc80f100c00f000c43f1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3fcc3333bc03fc0c00f
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 9695101217
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d0cc340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff330003cfc330f038f0333cccc30320f0c8f3cd3c334fccd3ff34300e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 9695109217
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3f3340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303cf3333c0ccfc333fccc3c0e0cc383c323ff3430320c0383f0e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 9695117217
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd000c400f1030343ff0ff3c033f0fcfc3fff0
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0c0c83c320c0380fcd3f33403cd3cf34ffcd
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3fccc000f0cc3cf3333c0ccfc3300ccc0f33
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 10015045237
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fc33003fc32c3c4c32303bc31c0c4c31f330030c030ccc00c40f1
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 10015045277
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e3038f320fc4c320038fcc00c40cc00c00f033300f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3ccff33f3cc03330cf0cecc38f0e333bc33
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 10015045337
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cfff3f0ccc0e3c3bf3330c803103c4ccc00c030c3f30f32
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 10015045377
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f130c8f323f3003100c00f033300f1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcc00f00cfc333c38cce3f3bf33
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 10015045397
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fffcc00ffcccf0ef0cfcf33cc80f130c8fcc00c0ccc00c4c0e
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 10015045537
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc80f10fc4c320ff0ffc00c03f033f0031
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3cfff3003fc333c38cce3f3bf33
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 10015045577
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f130c8f323ff003100c00f033f00f1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcc00ff0cc33333383ce3f3bf33
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 10143045217
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fffcc00ffcccfcef0cfcf33c38f3230380f100c003130c8cce
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 10207093217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf003cccff3cfc33fccfff33038c323cc80f100c00310c34f0e
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 10207173217
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c323cc8c0e03c43f100c00f000c433d
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf003c30f333fcf33f3bc33fccfff3
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 8991389257
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83f1003430d033003100c00f00fc00f1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f3800f0fc8c0e0cc8f3203c8f0e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 8991437437
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf0e003cf323334fcd30c8c0e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 9759733217
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0380ce0ccc00d30c80f100c003133c4c0e
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 9759813217
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320fc403d30c80f100c00f000c4cf1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ccc00f303c0cef038f0efc38cce
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 10973493217
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cc33330383cd0008f0e03c4cf03fc033000c0c303cc00cd
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 10973501217
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c033c0cc00f330bcc2c008c02f008c0e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 10973573217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00f10fc4cf000c0c303cc03f0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00cc333003ccce0008c0e3c38fce
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 10973581217
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f4cf000c0c303cc0ff0
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c333003cfce3038f0e3338033
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 10270621237
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f0c03800320c3cbf00e3c3c40331003c43030000c3c0303c03000cd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 10270621257
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c7cccf033f0cff33f30f3c3c3000c0c303cc3ff0
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d0c3700dcfc400d3037f3103c7331f0c43313cc70f1
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80323f37fcdc0c8ccdf3340cd3c37f0dc3373cd
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3c00f3338fcec03fff2303bcf2fcc8cf23fc8f0e
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 10270621277
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc4f00c000c03030cc0c3f00c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0f20c03bc03200337c0cd000c830f2
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 10270621337
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303800f033403233cbc0c0cc400c00c0c3030300f1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 10270621377
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03233c8c0e0cc40f100c0c30f0300cd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 10270621457
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaa72000ec740003276715000139d9c540002b762810000cb38a040004ece2810000e659c5405a800a4ec016ac9ce76005ace739d8016b673276000000001804e4e0000600003800adc0016ae64e7600000003281
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa817000b39daae8002815bada000ae65aae80000150382000a0001438002b276aba2d5201d9d94002b273b55000b39ced54002d9ccb55016a3b39894b548000ca9000ae64ed56a9c8000382
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1424157) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x15b9cecc9d9ccb00769ce6c9cdcc98eceb39800280018000), (unpackWindows 5 3 5 0x5539016a5aa40028000), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1424157) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 10270621477
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e7671500016659c54000327671500013b38a0400000032810000cb38a040002b76281016b39ce76005ad9939d8016ac9ce760003800adc000000000602a9c8000180016a3b3276005a800a4ec
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa056eb68000000a817000ac9daae8b548000caa000b665aae8002ce76aba00000540e08002ce73b552d52000ed94002d993b55016a01d98940028eccb55000ac9ced54002800050e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1424157) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x2b739d993b599600ed39cd939d9931d9800280018000), (unpackWindows 4 3 5 0x16a5aa40028000), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1424157) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 10270621537
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0331f3f03fc3ff3c3cfcf0f3000c0c300fc0cfc
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cf0e3338fce33c8ff20fc40cd00c8c0e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 10270621577
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333800f303803233c8f0e03c7f3c0cc4f3000c0c30f0f00cd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 10398637217
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e0c0c0cd00c0c3003c4032
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 10718637217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c38303003cf323f3403230c8c0e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 11038637217
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd00334f0cd3f33430f10c0c43c31003c43cf1
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038300e3c0380c0e3ccc8ff32000c8f0323f0c8000e
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0c03c3c0f0cc3c03333cc38ff0e000cc000f
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 10270709437
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc003c4f03c3fcf030fc0fcc3f3f0000c03030fc0c3fff0
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3c300e0cf383fce000c80c323c3f40cfd3fff403f2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 10270709457
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333800f30380320fc8f0efcf40f1f0f4f3000c0c3033f00fd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 10270709497
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f2303800f03c40fd00c0c3033f0032
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 10975117217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3ccc00f3c380323038c333337ff003c7f3000c3c30f3c0fcd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 10975181217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33003ccce00c8c0e3c38fce
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 10975189217
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40f13fc3ff003f7f3033c3c3000c0c303cc3cf0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3330cc333003cf0e0f38c0e00c83f20c38033
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 11295045357
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e30cc00f03c403200c00cc0cc4cf2
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 10335845257
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f100c8c3200c433100c000c0c300f1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf3338fce3fc8c0e3c380c3
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 10335845457
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2f0c8ff100cbf3203c4c313cc403c00c03300cf0cf1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c0c3003cf0fff3bf0ef33830e303bc0e3c38003
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 10975845257
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c4ccf130cc4cf31003c43f0c300c43c0c000c0300c0cc30cc31
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccb30f20cccb33320fcc83c32cf0c8303233fc40032cc0c80332
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3b3fcecfc3b30cecf3383c0ecf038300eccfcb3ff2cc03b330e
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf3033c0ccf3333cc30f33c3cc00f033cc000f3303c00cf
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 10975845457
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffccbf0f2ff0c80032fc0cbf3323fcc4fc313ccc43c3c000c0303c3c0c400f1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0003c0c0f3f33c330e0fc38300efcfcbfff20f03800f3
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 11039853217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbc32fcc8f0d3fc4c0d00c80f130c4f31c3c0030c0c3330cfc0cf1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf003c03303ccc0ff338f0efc3bc0e0038c0e0c3bfce
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 11678621217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d000c40c31003c4f3f0000c0f0303c3c0fff0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fcc8300e0000c30320c33433cd0ff343332
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 11742613217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c380030cc83cd00c8c0e03c4cf03fc033000c0c303cc00cd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 11742693217
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00f10fc4cf000c0c303cc03f0
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f38003003cf0e00c83323038cce
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 11742701217
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f4cf000c0c303cc0ff0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c003003ccce0cc8c0e3c38fce
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 11996965217
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0ef03800303c4cf100c303000c4c02
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 11998621217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0e000cf323f34c32303830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 11998629217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0e000cc0e30c8f320c38ccd00c40f1f3c0030f0c3f30ffc0fcd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 11998637217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c003003cc0e30c8f323c38ccd00c40f1f3c0030f0c3f30ffc0fcd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 11998701217
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f10fc4cfdf3c3ff000c3c30fcc0031
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f38003003cf0e30c8f323038cce
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 11998709217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403103c7cf000c3c30fcc3ff0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0cf0e30c8f3230383ce
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 11998717217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403103c7cf000c3c30fcc3ff0
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c303003cf0e30c8f323038003
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 12255101217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc0e00cc00f03c40cd00c0c300cc4cf2
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 12252957277
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc03c7cf03fc3c3000c0c3033c3ff0
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf0cccf330fcf3ce00ccc0e3ff700ec338c33
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 12252957457
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf003c30f00ccc0e3c383f3fcf40f1f0f4f3000c0c3033f00fd
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 12252957477
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0e00cc3f303c40fd00c0c3033f0c0e
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 12317765337
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e00ccc3100c000c30300f1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 12317765377
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0038c0e00cc0f100c0c0c30c7c02
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 12317765537
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008f3103c43f13cf00fc00c03f030f0c31
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f38033003cf0ef30bfc23038cce
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 12317765577
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033f0380ce0ccccf1f008c3100c0c3c03c4c0e
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 12317765597
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033c333f038033003ccf1f008c3100c0c3c03c4c0e
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 12318621217
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030343031030c43c313ffc3fff0ff3c0f3f0fcfc00031
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcd3ff34fccd0cf34f3cd0c334f0cd0cc340f0d0fc343ccd
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330003cff320c0383c0e0ccc8f3323c0c83c323f0c83f32
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 12318629217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c3f0e0f038330e000ccf3323fcc8f0323cf34ffcd3f0c8300e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 12318637217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c000f0f03800330303cf3323fcc8f0323cf34ffcd3f0c8300e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 12319365337
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c38033ffcbf32f3c8c0e03c4c313cc4ccc00c030c3f33c32
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 12319365377
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c38033303bcf2ffc830ef0c8f3103c4fcc00c0ccc30c7f32
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 12319365537
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8f3103c43f10ff0ffc00c03f033f0c31
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f38033003cf0ef3cbff23038cce
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 12319365577
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23fc7c32fcc8f3103c4ffc00c0cfc30c4cf1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0330ccc00ff3383cef038f0efc3bfce
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 12319365597
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23fc7c32fcc8f3103c4ffc00c0cfc30c4cf1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f0f3c333003cc0ff33bfcef038f0efc38033
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 12382621217
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0e00ccf323f34c32303830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 12382629217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c380333038c323cc830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 12382637217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc00f3038c323cc8f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 12382701217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f38033003cf0e30c8f323038cce
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 12700965257
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc0e0308c0e00cc0f133c400c00c303000c4c02
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 12700965457
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0380c23038033f3c40f133c403c00c303030c7c02
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 12702733217
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0ef03803333c4c0d00c303003c40f2
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 14110093457
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0337c023038c3100c0c3000f00f1
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 14111693457
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf130340f103f0c31c3c4cf000f0c3000c3030f0c303c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff03f333803f30ffc3230383cdc334ccdcf37c0e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15133461217
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc03f0f34c0230380f10034cf000c0c3000c40cd
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 15263061217
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3338c32303bc3303340f10034cf000c0c3000c43cd
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 14367701217
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30380ce0c0c00d033403100c0c3003c4c32
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 15007701217
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ffc3f33cfcf300ff3333ccf0ce30380ce0ccff33
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 15263069217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec038fcd0334ccd03cbf30f3c3c3000c0c303cc00f1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0cccf3300ff0ce00ccf0e0c3b30e0338c33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 14109021277
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c033331
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00fccc203370cd000bcc2
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 14365341217
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300fc0300fc003f30b00e303b003
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 15005341217
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3300ff00e3038c3303c40cd00c0c300cc4cc2
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 14109501217
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303803f33080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 14366141217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00c380c0300c0c00cd0c3080331000c03030003c4300e
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 15006141217
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd67ad6b536739eb5ad4dace7ad6b534f9a8003e2d9ce6000f8b6b398003e2d0000005f8f40006b5ad1d0001ad68a0400002fc281001e0002e8000000001809cd6000060335580001800000000ca04000735ad1d
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe3e6b59407c807cd55000fad6b59407ceb5ad55ace601f3537359807cd4d01f3cd6b554f9a8f9ad4dace63e6b5373598f9ad4d3e6bcd6b536739f35ad4dace7cd6b537359f35ad4d9ce63e6b536739807cd4d
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072377998669) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ce7ad6a7ac07cf35aac33e6a000177c07c8017ac3000e0bc32cc003eb50cb301f3ad6ab0e739800058f00017830e0c0006a0c383000bcd6a1a800002f06160001ad41858002eb5a86a000a005e1c80000008797
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b3980039f3cd6601f27ae73980039f39ce601f27af3598f9a9eb3e6a3e6a7aeb39807c9eb9ce63e6a7af359f35a9eb3e6bcd6a7ae739f35a9ebcd67ad6a7acf9aeb5a9ebace7cd6a7aeb398f9a9eb
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970485107179) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7c1f35cd6b5ad0017d6a00bc00018000), (unpackWindows 7 3 5 0x3e4f9ae6b3ace739cc0038000), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072377998669) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970485107179) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14110621277
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00fccf203370cdc0cbcf2
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 14110621377
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0334cf2303833100c0c30f0300f1
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 14110621577
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f3ffc0cc4ff000c0c3033c3c3c
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce00fcc0e0f34cf23fc8cce
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 14175101217
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c3ccf0ffcc3f330f3cc3c0f0ff0c3cc300f0c03030000c3c030fc0c3c330
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d0cc34f3f13c3c4fcf13ffc4003100cc7cff0f0fc3f3f0fffc000f1
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff03bf30efc0383cf20c0383c0e0f0c8ffcd0c0c8fccd00334f0cd3cf3430f2
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfcf03f3fc0c003f3f0fcf0033f00ff3cefc33bfccefff38f303
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 14239101217
noncomputable def c384tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5576000002834000069069015000020690140400000000c5010000106901404000001d805011472000001404001300001d305d84c000074c155cf000003000000000000c0055cf000003007d73c00000c01f5c800000501
noncomputable def c384tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x155d80007604d7d760001d813400000007604d55760381a5505f5d80e06954115760001d813555d8690695417d761a41a550577d70000e03d0055c000380f585570000e03d15761a41a550455d80e069541
noncomputable def c384tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235311125) c384tlll c384tllr
noncomputable def c384tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1577e0690697555df81a41a5d000160690697555df41a41a5d7d77d06906975761581a41a5d5d85506906975f5d80e069055000150690697455d80e06905555761a41a4155f5d86906905555760381a415455df41a41a5d
noncomputable def c384tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x177d781a41f610055c07607d84015781a41f616155d06907d8577d741a41f616155e06907d85f5df00381a5d6155c000a7d8455df00381a5d0001400e06975761500381a5d5577c00e06974015741a41f61
noncomputable def c384tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 551815278238301) c384tlrl c384tlrr
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94387963334741) c384tll c384tlr
noncomputable def c384trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7d76000035604720500000702157600003560585570e06907d5df5c381a41f555d80000d5815df5da41a41f401576906907d6155da41a41f555d881a415695df5c07607d8555d841a415695576000e055a401570e06907d
noncomputable def c384trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x155df0e0697427d77c381a5d0976150e0697427d77da41a5d0800050e0697421577c381a5d097615690697421577da41a5d0955df0000172a0001400003039761500000c0e00015a41a5d0955df69069742
noncomputable def c384trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 406840777115394) c384trll c384trlr
noncomputable def c384trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6155c381a610c55d80003135700000000c4c5d77d7000008036155c00003c3d8557690698437d77c001d5e0855df000757825577c001d5e0976150000d7825d85606905da976150038176a00014001d5e08814700000803
noncomputable def c384trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x177d700000f776155c0003620d77d70038186b0055c00e061ad85570038186b0055c00003ddc015781a4186b6155e069061ad855741a4186b7d760000c4d5c015741a4186b5df5d069061ad77d781a4186b
noncomputable def c384trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375861178209111) c384trrl c384trrr
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411308644374378) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428083716300641) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x380001d0e069a41a81a4106900000c0000), (unpackWindows 17 3 6 0x1f5df5577c55df7d76155d81576177d76155c01575d855f5c81472081475c8147205000140000), c384t⟩
theorem c384tlll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlll.values = true := by
  decide +kernel
theorem c384tllr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tllr.values = true := by
  decide +kernel
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235311125) c384tlll c384tllr (by decide +kernel) c384tlll_closed c384tllr_closed
theorem c384tlrl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlrl.values = true := by
  decide +kernel
theorem c384tlrr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlrr.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 551815278238301) c384tlrl c384tlrr (by decide +kernel) c384tlrl_closed c384tlrr_closed
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94387963334741) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trll.values = true := by
  decide +kernel
theorem c384trlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trlr.values = true := by
  decide +kernel
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 406840777115394) c384trll c384trlr (by decide +kernel) c384trll_closed c384trlr_closed
theorem c384trrl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trrl.values = true := by
  decide +kernel
theorem c384trrr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trrr.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375861178209111) c384trrl c384trrr (by decide +kernel) c384trrl_closed c384trrr_closed
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411308644374378) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428083716300641) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 14303101217
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x79b2000001c0801530e059d512072000001c0800050038164d4d44c000380d40000000660451535000e0593400000e058e1500002058e140400000198050100044000064a00000000003001533400000c0144cd00000300000000003140401530000e035
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x137530000d4830054c00e0516c015300000d6700000000a445d379b000008034d44c0000343d375300029e531c81c0000200c54d40000d3820001400194e0800050e05933a7535000002839d4de00001b2a1537400e04d69b20700000803
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xe00006438160000c0000), (unpackWindows 13 3 6 0x1d4de15375379b1535137534d44c015379b2081c86c81c7207000140000), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
