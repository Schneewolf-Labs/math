import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4282M : Machine 4 := unpackMachine4 174623477
noncomputable def c4282tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be748d22c0003d9947943be601d22c00038003794000000006032f380001807af20001e50003d194794
noncomputable def c4282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14b328757978003a1d00011a3287400051942813be6ca5a2c1eb400002810000000ca040005994281
noncomputable def c4282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029141907632) c4282tll c4282tlr
noncomputable def c4282trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd63a32994077c691a4d01df4b46934003b29663d7af201d18f4003d23463d000f68d18f40778e91a4d
noncomputable def c4282trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd6000100c077c68c9d201df4b32748ef58005ca200000194e08000328538201de00016380778e8c9d2
noncomputable def c4282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1621215937410) c4282trl c4282trr
noncomputable def c4282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32163580717) c4282tl c4282tr
noncomputable def c4282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x194b5a34a46966528ca0074a5a31a44748d2cc8d183a300018000), (unpackWindows 6 3 5 0x1ebcaf2f01de77ac0038000), c4282t⟩
theorem c4282tll_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282tll.values = true := by
  decide +kernel
theorem c4282tlr_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282tlr.values = true := by
  decide +kernel
theorem c4282tl_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029141907632) c4282tll c4282tlr (by decide +kernel) c4282tll_closed c4282tlr_closed
theorem c4282trl_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282trl.values = true := by
  decide +kernel
theorem c4282trr_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282trr.values = true := by
  decide +kernel
theorem c4282tr_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1621215937410) c4282trl c4282trr (by decide +kernel) c4282trl_closed c4282trr_closed
theorem c4282t_closed : every (GhostNGram.checkLocal c4282M c4282S 2) c4282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32163580717) c4282tl c4282tr (by decide +kernel) c4282tl_closed c4282tr_closed
noncomputable def c4282 : VerifiedNonhalting4 := ⟨c4282M,
  GhostNGram.check_neverHalts c4282M c4282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4282t_closed)⟩
noncomputable def c4283M : Machine 4 := unpackMachine4 174631477
noncomputable def c4283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d3337ccd33f303100c3c30f0f00f1
noncomputable def c4283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833e33cbcf20fc8f3e
noncomputable def c4283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4283tl c4283tr
noncomputable def c4283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4283t⟩
theorem c4283tl_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283tl.values = true := by
  decide +kernel
theorem c4283tr_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283tr.values = true := by
  decide +kernel
theorem c4283t_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4283tl c4283tr (by decide +kernel) c4283tl_closed c4283tr_closed
noncomputable def c4283 : VerifiedNonhalting4 := ⟨c4283M,
  GhostNGram.check_neverHalts c4283M c4283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4283t_closed)⟩
noncomputable def c4284M : Machine 4 := unpackMachine4 174655477
noncomputable def c4284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4284t⟩
theorem c4284t_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284t.values = true := by
  decide +kernel
noncomputable def c4284 : VerifiedNonhalting4 := ⟨c4284M,
  GhostNGram.check_neverHalts c4284M c4284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4284t_closed)⟩
noncomputable def c4285M : Machine 4 := unpackMachine4 174671477
noncomputable def c4285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4285t⟩
theorem c4285t_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285t.values = true := by
  decide +kernel
noncomputable def c4285 : VerifiedNonhalting4 := ⟨c4285M,
  GhostNGram.check_neverHalts c4285M c4285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4285t_closed)⟩
noncomputable def c4286M : Machine 4 := unpackMachine4 238575477
noncomputable def c4286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c4286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cff2ffcbc3e30c83f23337ccdc0cb3f2
noncomputable def c4286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4286tl c4286tr
noncomputable def c4286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4286t⟩
theorem c4286tl_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286tl.values = true := by
  decide +kernel
theorem c4286tr_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286tr.values = true := by
  decide +kernel
theorem c4286t_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4286tl c4286tr (by decide +kernel) c4286tl_closed c4286tr_closed
noncomputable def c4286 : VerifiedNonhalting4 := ⟨c4286M,
  GhostNGram.check_neverHalts c4286M c4286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4286t_closed)⟩
noncomputable def c4287M : Machine 4 := unpackMachine4 238583477
noncomputable def c4287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c4287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03cfc8ff2ffc80f2c3cb0323337ccdf0c83f2
noncomputable def c4287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4287tl c4287tr
noncomputable def c4287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4287t⟩
theorem c4287tl_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287tl.values = true := by
  decide +kernel
theorem c4287tr_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287tr.values = true := by
  decide +kernel
theorem c4287t_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4287tl c4287tr (by decide +kernel) c4287tl_closed c4287tr_closed
noncomputable def c4287 : VerifiedNonhalting4 := ⟨c4287M,
  GhostNGram.check_neverHalts c4287M c4287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4287t_closed)⟩
noncomputable def c4288M : Machine 4 := unpackMachine4 238591477
noncomputable def c4288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337cfc00c0c3033f00f1
noncomputable def c4288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300fff20fcb3f23fc803e
noncomputable def c4288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4288tl c4288tr
noncomputable def c4288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4288t⟩
theorem c4288tl_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tl.values = true := by
  decide +kernel
theorem c4288tr_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tr.values = true := by
  decide +kernel
theorem c4288t_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4288tl c4288tr (by decide +kernel) c4288tl_closed c4288tr_closed
noncomputable def c4288 : VerifiedNonhalting4 := ⟨c4288M,
  GhostNGram.check_neverHalts c4288M c4288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4288t_closed)⟩
noncomputable def c4289M : Machine 4 := unpackMachine4 238615477
noncomputable def c4289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf0333c00cf0f03cfc0f0c33c3ccc03330cccc3f030000c3303000cc3f330
noncomputable def c4289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccdf3337f0cdf0334f0cd0333400f1033c430fc3ccf3f33c0f3f0c0cd
noncomputable def c4289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c4289tll c4289tlr
noncomputable def c4289trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf23f3cbf0f2cc3c8f0f20f3cbc032fc0cbfccdcf334fccd300c830f2
noncomputable def c4289trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc3ff30f30c3cc00ff003fc30cc33ef0cfbc03e00fc8c03e3c0f8f33e
noncomputable def c4289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c4289trl c4289trr
noncomputable def c4289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c4289tl c4289tr
noncomputable def c4289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c4289t⟩
theorem c4289tll_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289tll.values = true := by
  decide +kernel
theorem c4289tlr_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289tlr.values = true := by
  decide +kernel
theorem c4289tl_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c4289tll c4289tlr (by decide +kernel) c4289tll_closed c4289tlr_closed
theorem c4289trl_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289trl.values = true := by
  decide +kernel
theorem c4289trr_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289trr.values = true := by
  decide +kernel
theorem c4289tr_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c4289trl c4289trr (by decide +kernel) c4289trl_closed c4289trr_closed
theorem c4289t_closed : every (GhostNGram.checkLocal c4289M c4289S 2) c4289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c4289tl c4289tr (by decide +kernel) c4289tl_closed c4289tr_closed
noncomputable def c4289 : VerifiedNonhalting4 := ⟨c4289M,
  GhostNGram.check_neverHalts c4289M c4289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4289t_closed)⟩
noncomputable def c4290M : Machine 4 := unpackMachine4 238655477
noncomputable def c4290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c4290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cff2ffcbc3ef0c83f233f7cfdc0cb3f2
noncomputable def c4290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4290tl c4290tr
noncomputable def c4290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4290t⟩
theorem c4290tl_closed : every (GhostNGram.checkLocal c4290M c4290S 1) c4290tl.values = true := by
  decide +kernel
theorem c4290tr_closed : every (GhostNGram.checkLocal c4290M c4290S 1) c4290tr.values = true := by
  decide +kernel
theorem c4290t_closed : every (GhostNGram.checkLocal c4290M c4290S 1) c4290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4290tl c4290tr (by decide +kernel) c4290tl_closed c4290tr_closed
noncomputable def c4290 : VerifiedNonhalting4 := ⟨c4290M,
  GhostNGram.check_neverHalts c4290M c4290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4290t_closed)⟩
noncomputable def c4291M : Machine 4 := unpackMachine4 238671477
noncomputable def c4291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0f8ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c4291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4291t⟩
theorem c4291t_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291t.values = true := by
  decide +kernel
noncomputable def c4291 : VerifiedNonhalting4 := ⟨c4291M,
  GhostNGram.check_neverHalts c4291M c4291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4291t_closed)⟩
noncomputable def c4292M : Machine 4 := unpackMachine4 238711477
noncomputable def c4292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03ffcbc3ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4292t⟩
theorem c4292t_closed : every (GhostNGram.checkLocal c4292M c4292S 1) c4292t.values = true := by
  decide +kernel
noncomputable def c4292 : VerifiedNonhalting4 := ⟨c4292M,
  GhostNGram.check_neverHalts c4292M c4292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4292t_closed)⟩
noncomputable def c4293M : Machine 4 := unpackMachine4 302567477
noncomputable def c4293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc3e3fcbff2000f0f10fcbcfc00c0cfc03c73f2
noncomputable def c4293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4293t⟩
theorem c4293t_closed : every (GhostNGram.checkLocal c4293M c4293S 1) c4293t.values = true := by
  decide +kernel
noncomputable def c4293 : VerifiedNonhalting4 := ⟨c4293M,
  GhostNGram.check_neverHalts c4293M c4293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4293t_closed)⟩
noncomputable def c4294M : Machine 4 := unpackMachine4 430575477
noncomputable def c4294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4c3c00c3c30c0f3c3c
noncomputable def c4294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033fcbff2f0f83f2f334c32f0cb3f2
noncomputable def c4294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4294tl c4294tr
noncomputable def c4294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4294t⟩
theorem c4294tl_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tl.values = true := by
  decide +kernel
theorem c4294tr_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tr.values = true := by
  decide +kernel
theorem c4294t_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4294tl c4294tr (by decide +kernel) c4294tl_closed c4294tr_closed
noncomputable def c4294 : VerifiedNonhalting4 := ⟨c4294M,
  GhostNGram.check_neverHalts c4294M c4294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4294t_closed)⟩
noncomputable def c4295M : Machine 4 := unpackMachine4 430583477
noncomputable def c4295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03403103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c4295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cff2ffcbc3ec3c83f2f337c3203cb3f2
noncomputable def c4295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4295tl c4295tr
noncomputable def c4295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4295t⟩
theorem c4295tl_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295tl.values = true := by
  decide +kernel
theorem c4295tr_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295tr.values = true := by
  decide +kernel
theorem c4295t_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4295tl c4295tr (by decide +kernel) c4295tl_closed c4295tr_closed
noncomputable def c4295 : VerifiedNonhalting4 := ⟨c4295M,
  GhostNGram.check_neverHalts c4295M c4295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4295t_closed)⟩
noncomputable def c4296M : Machine 4 := unpackMachine4 430591477
noncomputable def c4296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334cfcf3f00f1c0f0c3c00c3c3000f3c3c
noncomputable def c4296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03ef0f8c03cfc8ff230cbc320fcbff2
noncomputable def c4296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4296tl c4296tr
noncomputable def c4296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4296t⟩
theorem c4296tl_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296tl.values = true := by
  decide +kernel
theorem c4296tr_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296tr.values = true := by
  decide +kernel
theorem c4296t_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4296tl c4296tr (by decide +kernel) c4296tl_closed c4296tr_closed
noncomputable def c4296 : VerifiedNonhalting4 := ⟨c4296M,
  GhostNGram.check_neverHalts c4296M c4296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4296t_closed)⟩
noncomputable def c4297M : Machine 4 := unpackMachine4 430615477
noncomputable def c4297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3cfcf3c3c00c3c3030f033c
noncomputable def c4297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f2f0f8cf23337ccdf0cbcf2
noncomputable def c4297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4297tl c4297tr
noncomputable def c4297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4297t⟩
theorem c4297tl_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297tl.values = true := by
  decide +kernel
theorem c4297tr_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297tr.values = true := by
  decide +kernel
theorem c4297t_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4297tl c4297tr (by decide +kernel) c4297tl_closed c4297tr_closed
noncomputable def c4297 : VerifiedNonhalting4 := ⟨c4297M,
  GhostNGram.check_neverHalts c4297M c4297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4297t_closed)⟩
noncomputable def c4298M : Machine 4 := unpackMachine4 430623477
noncomputable def c4298tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11a3287400051942810001463287400000032813be6c8d22c0ef9d2348b00000c650a04ef9c68c8b001de0022eb0ef98e8c8b0000ec651e5000000001807df200006000038003794000f4651e50ef980748b0
noncomputable def c4298tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef5800040301de3a32748077c68c9d23bee0003288000328538201de0001638077d18c9d23bee000e994077c691a4d01de01d1974077d191a4d000ec8d18f4003d23463d01de3a469340000065382
noncomputable def c4298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954779197) c4298tl c4298tr
noncomputable def c4298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5234646946518ca00748d223a468c8c68c1d1946300018000), (unpackWindows 4 3 5 0x3bee03bc0038000), c4298t⟩
theorem c4298tl_closed : every (GhostNGram.checkLocal c4298M c4298S 2) c4298tl.values = true := by
  decide +kernel
theorem c4298tr_closed : every (GhostNGram.checkLocal c4298M c4298S 2) c4298tr.values = true := by
  decide +kernel
theorem c4298t_closed : every (GhostNGram.checkLocal c4298M c4298S 2) c4298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954779197) c4298tl c4298tr (by decide +kernel) c4298tl_closed c4298tr_closed
noncomputable def c4298 : VerifiedNonhalting4 := ⟨c4298M,
  GhostNGram.check_neverHalts c4298M c4298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4298t_closed)⟩
noncomputable def c4299M : Machine 4 := unpackMachine4 430631477
noncomputable def c4299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f3c33f00f1f0f033c00c3c3030f0f3c
noncomputable def c4299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833e33cbcf20fc8f3e
noncomputable def c4299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4299tl c4299tr
noncomputable def c4299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4299t⟩
theorem c4299tl_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299tl.values = true := by
  decide +kernel
theorem c4299tr_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299tr.values = true := by
  decide +kernel
theorem c4299t_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4299tl c4299tr (by decide +kernel) c4299tl_closed c4299tr_closed
noncomputable def c4299 : VerifiedNonhalting4 := ⟨c4299M,
  GhostNGram.check_neverHalts c4299M c4299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4299t_closed)⟩
noncomputable def c4300M : Machine 4 := unpackMachine4 430655477
noncomputable def c4300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f7c320fc8cfc03c4c3c00c3c30f0f0cfd
noncomputable def c4300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4300t⟩
theorem c4300t_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300t.values = true := by
  decide +kernel
noncomputable def c4300 : VerifiedNonhalting4 := ⟨c4300M,
  GhostNGram.check_neverHalts c4300M c4300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4300t_closed)⟩
noncomputable def c4301M : Machine 4 := unpackMachine4 430671477
noncomputable def c4301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f7c320fc8cfc03c4c3c00c3c30f0f0cfd
noncomputable def c4301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4301t⟩
theorem c4301t_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301t.values = true := by
  decide +kernel
noncomputable def c4301 : VerifiedNonhalting4 := ⟨c4301M,
  GhostNGram.check_neverHalts c4301M c4301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4301t_closed)⟩
noncomputable def c4302M : Machine 4 := unpackMachine4 494583477
noncomputable def c4302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0370f1c0c40f1c034cfcf3f0c3c00c3c30f0f0031
noncomputable def c4302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03cfc8ff2ffc8cf2f3c80f2f337c32c3c83f2
noncomputable def c4302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4302tl c4302tr
noncomputable def c4302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4302t⟩
theorem c4302tl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tl.values = true := by
  decide +kernel
theorem c4302tr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tr.values = true := by
  decide +kernel
theorem c4302t_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4302tl c4302tr (by decide +kernel) c4302tl_closed c4302tr_closed
noncomputable def c4302 : VerifiedNonhalting4 := ⟨c4302M,
  GhostNGram.check_neverHalts c4302M c4302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4302t_closed)⟩
noncomputable def c4303M : Machine 4 := unpackMachine4 494591477
noncomputable def c4303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d033400dc034c0df3f00f100c0c3033f30f1
noncomputable def c4303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03ef0f8c03cfc8ff200cb0320fcbff2
noncomputable def c4303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4303tl c4303tr
noncomputable def c4303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4303t⟩
theorem c4303tl_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303tl.values = true := by
  decide +kernel
theorem c4303tr_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303tr.values = true := by
  decide +kernel
theorem c4303t_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4303tl c4303tr (by decide +kernel) c4303tl_closed c4303tr_closed
noncomputable def c4303 : VerifiedNonhalting4 := ⟨c4303M,
  GhostNGram.check_neverHalts c4303M c4303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4303t_closed)⟩
noncomputable def c4304M : Machine 4 := unpackMachine4 494615477
noncomputable def c4304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf0cfc30f3c3c00c3c3000f033c
noncomputable def c4304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcf20fcbc3e30cbc32f034ccdf334cf2
noncomputable def c4304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4304tl c4304tr
noncomputable def c4304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4304t⟩
theorem c4304tl_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304tl.values = true := by
  decide +kernel
theorem c4304tr_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304tr.values = true := by
  decide +kernel
theorem c4304t_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4304tl c4304tr (by decide +kernel) c4304tl_closed c4304tr_closed
noncomputable def c4304 : VerifiedNonhalting4 := ⟨c4304M,
  GhostNGram.check_neverHalts c4304M c4304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4304t_closed)⟩
noncomputable def c4305M : Machine 4 := unpackMachine4 494623477
noncomputable def c4305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c4305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d3cc340c0d0f034fc0d00034300d0f3f00031003c4f00d
noncomputable def c4305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c4305tll c4305tlr
noncomputable def c4305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf200fc8fc323ccc8ff323cf34ffcd3fc34f0cd3f334f032
noncomputable def c4305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fff0fff03fc30ffcc3fc00ffc033f0f8f33e3fcfbf303
noncomputable def c4305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c4305trl c4305trr
noncomputable def c4305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c4305tl c4305tr
noncomputable def c4305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4305t⟩
theorem c4305tll_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305tll.values = true := by
  decide +kernel
theorem c4305tlr_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305tlr.values = true := by
  decide +kernel
theorem c4305tl_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c4305tll c4305tlr (by decide +kernel) c4305tll_closed c4305tlr_closed
theorem c4305trl_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305trl.values = true := by
  decide +kernel
theorem c4305trr_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305trr.values = true := by
  decide +kernel
theorem c4305tr_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c4305trl c4305trr (by decide +kernel) c4305trl_closed c4305trr_closed
theorem c4305t_closed : every (GhostNGram.checkLocal c4305M c4305S 2) c4305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c4305tl c4305tr (by decide +kernel) c4305tl_closed c4305tr_closed
noncomputable def c4305 : VerifiedNonhalting4 := ⟨c4305M,
  GhostNGram.check_neverHalts c4305M c4305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4305t_closed)⟩
noncomputable def c4306M : Machine 4 := unpackMachine4 494631477
noncomputable def c4306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d0033400f100034300d0cfc03ff0000c030300c3c030fc
noncomputable def c4306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00c303e3c0f8300303cc803f203f34003200cc8003e
noncomputable def c4306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c4306tl c4306tr
noncomputable def c4306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4306t⟩
theorem c4306tl_closed : every (GhostNGram.checkLocal c4306M c4306S 2) c4306tl.values = true := by
  decide +kernel
theorem c4306tr_closed : every (GhostNGram.checkLocal c4306M c4306S 2) c4306tr.values = true := by
  decide +kernel
theorem c4306t_closed : every (GhostNGram.checkLocal c4306M c4306S 2) c4306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c4306tl c4306tr (by decide +kernel) c4306tl_closed c4306tr_closed
noncomputable def c4306 : VerifiedNonhalting4 := ⟨c4306M,
  GhostNGram.check_neverHalts c4306M c4306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4306t_closed)⟩
noncomputable def c4307M : Machine 4 := unpackMachine4 494655477
noncomputable def c4307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc3233f7cfd0fc80f130f7c3c00c3c3033f3c3d
noncomputable def c4307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4307t⟩
theorem c4307t_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307t.values = true := by
  decide +kernel
noncomputable def c4307 : VerifiedNonhalting4 := ⟨c4307M,
  GhostNGram.check_neverHalts c4307M c4307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4307t_closed)⟩
noncomputable def c4308M : Machine 4 := unpackMachine4 494671477
noncomputable def c4308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c4308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4308t⟩
theorem c4308t_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308t.values = true := by
  decide +kernel
noncomputable def c4308 : VerifiedNonhalting4 := ⟨c4308M,
  GhostNGram.check_neverHalts c4308M c4308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4308t_closed)⟩
noncomputable def c4309M : Machine 4 := unpackMachine4 494679477
noncomputable def c4309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f2f0f8c3d00c0cfc03c7c3d
noncomputable def c4309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4309t⟩
theorem c4309t_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309t.values = true := by
  decide +kernel
noncomputable def c4309 : VerifiedNonhalting4 := ⟨c4309M,
  GhostNGram.check_neverHalts c4309M c4309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4309t_closed)⟩
noncomputable def c4310M : Machine 4 := unpackMachine4 494695477
noncomputable def c4310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc3d0fc8c3ef3f00f100c00fc33f0c3d
noncomputable def c4310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4310t⟩
theorem c4310t_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310t.values = true := by
  decide +kernel
noncomputable def c4310 : VerifiedNonhalting4 := ⟨c4310M,
  GhostNGram.check_neverHalts c4310M c4310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4310t_closed)⟩
noncomputable def c4311M : Machine 4 := unpackMachine4 558567477
noncomputable def c4311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330fbc3e03c403033f03f2
noncomputable def c4311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4311t⟩
theorem c4311t_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311t.values = true := by
  decide +kernel
noncomputable def c4311 : VerifiedNonhalting4 := ⟨c4311M,
  GhostNGram.check_neverHalts c4311M c4311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4311t_closed)⟩
noncomputable def c4312M : Machine 4 := unpackMachine4 5742567477
noncomputable def c4312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003fc3e000c0f100c0cfc0fcb003
noncomputable def c4312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4312t⟩
theorem c4312t_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312t.values = true := by
  decide +kernel
noncomputable def c4312 : VerifiedNonhalting4 := ⟨c4312M,
  GhostNGram.check_neverHalts c4312M c4312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4312t_closed)⟩
noncomputable def c4313M : Machine 4 := unpackMachine4 12142567477
noncomputable def c4313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc03003cc0f0fcbc3e00c0cfc03c4003
noncomputable def c4313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4313t⟩
theorem c4313t_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313t.values = true := by
  decide +kernel
noncomputable def c4313 : VerifiedNonhalting4 := ⟨c4313M,
  GhostNGram.check_neverHalts c4313M c4313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4313t_closed)⟩
noncomputable def c4314M : Machine 4 := unpackMachine4 15982567477
noncomputable def c4314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc0303c43f200c0cfcf0c7c3e
noncomputable def c4314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4314t⟩
theorem c4314t_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314t.values = true := by
  decide +kernel
noncomputable def c4314 : VerifiedNonhalting4 := ⟨c4314M,
  GhostNGram.check_neverHalts c4314M c4314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4314t_closed)⟩
noncomputable def c4315M : Machine 4 := unpackMachine4 18542567477
noncomputable def c4315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fc3f200c0cfc03c7c3e
noncomputable def c4315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4315t⟩
theorem c4315t_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315t.values = true := by
  decide +kernel
noncomputable def c4315 : VerifiedNonhalting4 := ⟨c4315M,
  GhostNGram.check_neverHalts c4315M c4315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4315t_closed)⟩
noncomputable def c4316M : Machine 4 := unpackMachine4 21102567477
noncomputable def c4316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3ef0fbc03f3f00f100c00fc33f03f2
noncomputable def c4316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4316t⟩
theorem c4316t_closed : every (GhostNGram.checkLocal c4316M c4316S 1) c4316t.values = true := by
  decide +kernel
noncomputable def c4316 : VerifiedNonhalting4 := ⟨c4316M,
  GhostNGram.check_neverHalts c4316M c4316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4316t_closed)⟩
noncomputable def c4317M : Machine 4 := unpackMachine4 23662567477
noncomputable def c4317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc030fcbc3e00c0cfc03c40fe
noncomputable def c4317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4317t⟩
theorem c4317t_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317t.values = true := by
  decide +kernel
noncomputable def c4317 : VerifiedNonhalting4 := ⟨c4317M,
  GhostNGram.check_neverHalts c4317M c4317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4317t_closed)⟩
noncomputable def c4318M : Machine 4 := unpackMachine4 24942567477
noncomputable def c4318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fc0c003f3fbffef00c3f2f0f8ffc00c0cfc03c7f3e
noncomputable def c4318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f0f0ffc3f0fc0ff
noncomputable def c4318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c4318tl c4318tr
noncomputable def c4318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4318t⟩
theorem c4318tl_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318tl.values = true := by
  decide +kernel
theorem c4318tr_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318tr.values = true := by
  decide +kernel
theorem c4318t_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c4318tl c4318tr (by decide +kernel) c4318tl_closed c4318tr_closed
noncomputable def c4318 : VerifiedNonhalting4 := ⟨c4318M,
  GhostNGram.check_neverHalts c4318M c4318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4318t_closed)⟩
noncomputable def c4319M : Machine 4 := unpackMachine4 750575477
noncomputable def c4319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfff2f0fb3f230c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c4319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4319t⟩
theorem c4319t_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319t.values = true := by
  decide +kernel
noncomputable def c4319 : VerifiedNonhalting4 := ⟨c4319M,
  GhostNGram.check_neverHalts c4319M c4319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4319t_closed)⟩
noncomputable def c4320M : Machine 4 := unpackMachine4 750583477
noncomputable def c4320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c4320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4320tl c4320tr
noncomputable def c4320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4320t⟩
theorem c4320tl_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320tl.values = true := by
  decide +kernel
theorem c4320tr_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320tr.values = true := by
  decide +kernel
theorem c4320t_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4320tl c4320tr (by decide +kernel) c4320tl_closed c4320tr_closed
noncomputable def c4320 : VerifiedNonhalting4 := ⟨c4320M,
  GhostNGram.check_neverHalts c4320M c4320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4320t_closed)⟩
noncomputable def c4321M : Machine 4 := unpackMachine4 750591477
noncomputable def c4321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3e30cfff2cfc8ff2c0fbccdc3c4ccdf3f0030f0c0cfc03c43f2
noncomputable def c4321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4321t⟩
theorem c4321t_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321t.values = true := by
  decide +kernel
noncomputable def c4321 : VerifiedNonhalting4 := ⟨c4321M,
  GhostNGram.check_neverHalts c4321M c4321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4321t_closed)⟩
noncomputable def c4322M : Machine 4 := unpackMachine4 750615477
noncomputable def c4322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3f2f0f8cf2f337c32f3c80f1fcf0cfc0cf0030f0c3c3c3cf0ccd
noncomputable def c4322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4322t⟩
theorem c4322t_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322t.values = true := by
  decide +kernel
noncomputable def c4322 : VerifiedNonhalting4 := ⟨c4322M,
  GhostNGram.check_neverHalts c4322M c4322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4322t_closed)⟩
noncomputable def c4323M : Machine 4 := unpackMachine4 750623477
noncomputable def c4323tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x468ca1d00018b3287400051942813be63c5a2c0000000328100016650a04003d9947943be748d22c0003800379400000000601eb48000180000f4651e50ef9da348b0
noncomputable def c4323tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1df8b32748ef580004830000ca14e08077800058e01df1a32748077c691a4d01df8b46934003da3463d01de01e2cb4003d23463d000e3c598f40000065382
noncomputable def c4323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973594149) c4323tl c4323tr
noncomputable def c4323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf03c5ad1a5234b3294653168c691c5991a300018000), (unpackWindows 4 3 5 0x1de77ac0038000), c4323t⟩
theorem c4323tl_closed : every (GhostNGram.checkLocal c4323M c4323S 2) c4323tl.values = true := by
  decide +kernel
theorem c4323tr_closed : every (GhostNGram.checkLocal c4323M c4323S 2) c4323tr.values = true := by
  decide +kernel
theorem c4323t_closed : every (GhostNGram.checkLocal c4323M c4323S 2) c4323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973594149) c4323tl c4323tr (by decide +kernel) c4323tl_closed c4323tr_closed
noncomputable def c4323 : VerifiedNonhalting4 := ⟨c4323M,
  GhostNGram.check_neverHalts c4323M c4323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4323t_closed)⟩
noncomputable def c4324M : Machine 4 := unpackMachine4 750631477
noncomputable def c4324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbc323337ccd33f0030f0c3c3c03c43f2
noncomputable def c4324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4324t⟩
theorem c4324t_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324t.values = true := by
  decide +kernel
noncomputable def c4324 : VerifiedNonhalting4 := ⟨c4324M,
  GhostNGram.check_neverHalts c4324M c4324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4324t_closed)⟩
noncomputable def c4325M : Machine 4 := unpackMachine4 750655477
noncomputable def c4325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c4325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4325t⟩
theorem c4325t_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325t.values = true := by
  decide +kernel
noncomputable def c4325 : VerifiedNonhalting4 := ⟨c4325M,
  GhostNGram.check_neverHalts c4325M c4325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4325t_closed)⟩
noncomputable def c4326M : Machine 4 := unpackMachine4 750671477
noncomputable def c4326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f43f2f0f80f100c3c3033f0cfd
noncomputable def c4326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4326t⟩
theorem c4326t_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326t.values = true := by
  decide +kernel
noncomputable def c4326 : VerifiedNonhalting4 := ⟨c4326M,
  GhostNGram.check_neverHalts c4326M c4326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4326t_closed)⟩
noncomputable def c4327M : Machine 4 := unpackMachine4 5934567477
noncomputable def c4327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0cfcf3f00f1
noncomputable def c4327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cfc33303ccfef0f80fec3fbcfe
noncomputable def c4327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4327tl c4327tr
noncomputable def c4327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4327t⟩
theorem c4327tl_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tl.values = true := by
  decide +kernel
theorem c4327tr_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tr.values = true := by
  decide +kernel
theorem c4327t_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4327tl c4327tr (by decide +kernel) c4327tl_closed c4327tr_closed
noncomputable def c4327 : VerifiedNonhalting4 := ⟨c4327M,
  GhostNGram.check_neverHalts c4327M c4327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4327t_closed)⟩
noncomputable def c4328M : Machine 4 := unpackMachine4 11054567477
noncomputable def c4328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe03c43f200c0cfcf0c4c3e
noncomputable def c4328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4328t⟩
theorem c4328t_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328t.values = true := by
  decide +kernel
noncomputable def c4328 : VerifiedNonhalting4 := ⟨c4328M,
  GhostNGram.check_neverHalts c4328M c4328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4328t_closed)⟩
noncomputable def c4329M : Machine 4 := unpackMachine4 12334567477
noncomputable def c4329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cccfef3fbc33f0f80f10fc8c3100c0cfcf0c40fe
noncomputable def c4329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4329t⟩
theorem c4329t_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329t.values = true := by
  decide +kernel
noncomputable def c4329 : VerifiedNonhalting4 := ⟨c4329M,
  GhostNGram.check_neverHalts c4329M c4329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4329t_closed)⟩
noncomputable def c4330M : Machine 4 := unpackMachine4 16174567477
noncomputable def c4330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43f200c0cfcf0c7c3e
noncomputable def c4330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4330t⟩
theorem c4330t_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330t.values = true := by
  decide +kernel
noncomputable def c4330 : VerifiedNonhalting4 := ⟨c4330M,
  GhostNGram.check_neverHalts c4330M c4330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4330t_closed)⟩
noncomputable def c4331M : Machine 4 := unpackMachine4 18734567477
noncomputable def c4331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43f200c0cfcf0c7c3e
noncomputable def c4331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4331t⟩
theorem c4331t_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331t.values = true := by
  decide +kernel
noncomputable def c4331 : VerifiedNonhalting4 := ⟨c4331M,
  GhostNGram.check_neverHalts c4331M c4331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4331t_closed)⟩
noncomputable def c4332M : Machine 4 := unpackMachine4 21294567477
noncomputable def c4332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffc3e33fbcfef0c40f100c0cfcf3f03f2
noncomputable def c4332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4332t⟩
theorem c4332t_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332t.values = true := by
  decide +kernel
noncomputable def c4332 : VerifiedNonhalting4 := ⟨c4332M,
  GhostNGram.check_neverHalts c4332M c4332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4332t_closed)⟩
noncomputable def c4333M : Machine 4 := unpackMachine4 23854567477
noncomputable def c4333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43f200c0cfcf0c7c3e
noncomputable def c4333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4333t⟩
theorem c4333t_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333t.values = true := by
  decide +kernel
noncomputable def c4333 : VerifiedNonhalting4 := ⟨c4333M,
  GhostNGram.check_neverHalts c4333M c4333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4333t_closed)⟩
noncomputable def c4334M : Machine 4 := unpackMachine4 878575477
noncomputable def c4334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4cfc00c3c30c0f3cfc
noncomputable def c4334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfff2f0fb3f230cbc320fc8ff2
noncomputable def c4334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4334tl c4334tr
noncomputable def c4334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4334t⟩
theorem c4334tl_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tl.values = true := by
  decide +kernel
theorem c4334tr_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tr.values = true := by
  decide +kernel
theorem c4334t_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4334tl c4334tr (by decide +kernel) c4334tl_closed c4334tr_closed
noncomputable def c4334 : VerifiedNonhalting4 := ⟨c4334M,
  GhostNGram.check_neverHalts c4334M c4334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4334t_closed)⟩
noncomputable def c4335M : Machine 4 := unpackMachine4 878583477
noncomputable def c4335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c4335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4335tl c4335tr
noncomputable def c4335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4335t⟩
theorem c4335tl_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335tl.values = true := by
  decide +kernel
theorem c4335tr_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335tr.values = true := by
  decide +kernel
theorem c4335t_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4335tl c4335tr (by decide +kernel) c4335tl_closed c4335tr_closed
noncomputable def c4335 : VerifiedNonhalting4 := ⟨c4335M,
  GhostNGram.check_neverHalts c4335M c4335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4335t_closed)⟩
noncomputable def c4336M : Machine 4 := unpackMachine4 878591477
noncomputable def c4336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337cfc00c3c3033f00f1
noncomputable def c4336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cfff20fcb3f23fcb03e
noncomputable def c4336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4336tl c4336tr
noncomputable def c4336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4336t⟩
theorem c4336tl_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336tl.values = true := by
  decide +kernel
theorem c4336tr_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336tr.values = true := by
  decide +kernel
theorem c4336t_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4336tl c4336tr (by decide +kernel) c4336tl_closed c4336tr_closed
noncomputable def c4336 : VerifiedNonhalting4 := ⟨c4336M,
  GhostNGram.check_neverHalts c4336M c4336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4336t_closed)⟩
noncomputable def c4337M : Machine 4 := unpackMachine4 878615477
noncomputable def c4337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3f2f0f8cf2f337c32f3c80f1fcf0cfc0cf0030f0c3c3c3cf0ccd
noncomputable def c4337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4337t⟩
theorem c4337t_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337t.values = true := by
  decide +kernel
noncomputable def c4337 : VerifiedNonhalting4 := ⟨c4337M,
  GhostNGram.check_neverHalts c4337M c4337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4337t_closed)⟩
noncomputable def c4338M : Machine 4 := unpackMachine4 878623477
noncomputable def c4338tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a3287400062cca1d00016650a04000000328100014650a05eb48003a1d3be768d22c0003d9947943be748d22c00038003794000000006016938000180000f4651e50ef9d3168b0
noncomputable def c4338tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77e2cc9d23bd6000120c077800058e00000194e08000328538201df1a32748077c691a4d01df8b46934003da3463d01de3a62cb4003d23463d000f4c598f5eb48000382
noncomputable def c4338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027974056997) c4338tl c4338tr
noncomputable def c4338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0xe98a62d68d291a5994a32801d3168c691c5991a300018000), (unpackWindows 5 3 5 0xef3bd6f5a40038000), c4338t⟩
theorem c4338tl_closed : every (GhostNGram.checkLocal c4338M c4338S 2) c4338tl.values = true := by
  decide +kernel
theorem c4338tr_closed : every (GhostNGram.checkLocal c4338M c4338S 2) c4338tr.values = true := by
  decide +kernel
theorem c4338t_closed : every (GhostNGram.checkLocal c4338M c4338S 2) c4338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027974056997) c4338tl c4338tr (by decide +kernel) c4338tl_closed c4338tr_closed
noncomputable def c4338 : VerifiedNonhalting4 := ⟨c4338M,
  GhostNGram.check_neverHalts c4338M c4338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4338t_closed)⟩
noncomputable def c4339M : Machine 4 := unpackMachine4 878631477
noncomputable def c4339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef0c8ccdf334cfc00c3c3003c43f2
noncomputable def c4339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4339t⟩
theorem c4339t_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339t.values = true := by
  decide +kernel
noncomputable def c4339 : VerifiedNonhalting4 := ⟨c4339M,
  GhostNGram.check_neverHalts c4339M c4339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4339t_closed)⟩
noncomputable def c4340M : Machine 4 := unpackMachine4 878655477
noncomputable def c4340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c4340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4340t⟩
theorem c4340t_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340t.values = true := by
  decide +kernel
noncomputable def c4340 : VerifiedNonhalting4 := ⟨c4340M,
  GhostNGram.check_neverHalts c4340M c4340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4340t_closed)⟩
noncomputable def c4341M : Machine 4 := unpackMachine4 878671477
noncomputable def c4341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc320fcbc3e03c4cfd00c3c3033f3cfd
noncomputable def c4341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4341t⟩
theorem c4341t_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341t.values = true := by
  decide +kernel
noncomputable def c4341 : VerifiedNonhalting4 := ⟨c4341M,
  GhostNGram.check_neverHalts c4341M c4341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4341t_closed)⟩
noncomputable def c4342M : Machine 4 := unpackMachine4 942567477
noncomputable def c4342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0fbc3303c403033f03f2
noncomputable def c4342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4342t⟩
theorem c4342t_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342t.values = true := by
  decide +kernel
noncomputable def c4342 : VerifiedNonhalting4 := ⟨c4342M,
  GhostNGram.check_neverHalts c4342M c4342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4342t_closed)⟩
noncomputable def c4343M : Machine 4 := unpackMachine4 1070567477
noncomputable def c4343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fcbc3ef3f003033f00f1
noncomputable def c4343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4343t⟩
theorem c4343t_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343t.values = true := by
  decide +kernel
noncomputable def c4343 : VerifiedNonhalting4 := ⟨c4343M,
  GhostNGram.check_neverHalts c4343M c4343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4343t_closed)⟩
noncomputable def c4344M : Machine 4 := unpackMachine4 1134575477
noncomputable def c4344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfff2f0fb3f230c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c4344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4344t⟩
theorem c4344t_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344t.values = true := by
  decide +kernel
noncomputable def c4344 : VerifiedNonhalting4 := ⟨c4344M,
  GhostNGram.check_neverHalts c4344M c4344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4344t_closed)⟩
noncomputable def c4345M : Machine 4 := unpackMachine4 1134583477
noncomputable def c4345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c4345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4345tl c4345tr
noncomputable def c4345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4345t⟩
theorem c4345tl_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345tl.values = true := by
  decide +kernel
theorem c4345tr_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345tr.values = true := by
  decide +kernel
theorem c4345t_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4345tl c4345tr (by decide +kernel) c4345tl_closed c4345tr_closed
noncomputable def c4345 : VerifiedNonhalting4 := ⟨c4345M,
  GhostNGram.check_neverHalts c4345M c4345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4345t_closed)⟩
noncomputable def c4346M : Machine 4 := unpackMachine4 1134591477
noncomputable def c4346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0cfcf3f30f1
noncomputable def c4346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03ecfc8ff2ffcb03e
noncomputable def c4346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4346tl c4346tr
noncomputable def c4346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4346t⟩
theorem c4346tl_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tl.values = true := by
  decide +kernel
theorem c4346tr_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tr.values = true := by
  decide +kernel
theorem c4346t_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4346tl c4346tr (by decide +kernel) c4346tl_closed c4346tr_closed
noncomputable def c4346 : VerifiedNonhalting4 := ⟨c4346M,
  GhostNGram.check_neverHalts c4346M c4346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4346t_closed)⟩
noncomputable def c4347M : Machine 4 := unpackMachine4 1134615477
noncomputable def c4347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3f2f0f8cf2f337c32f3c80f1fcf0cfc0cf0030f0c3c3c3cf0ccd
noncomputable def c4347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4347t⟩
theorem c4347t_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347t.values = true := by
  decide +kernel
noncomputable def c4347 : VerifiedNonhalting4 := ⟨c4347M,
  GhostNGram.check_neverHalts c4347M c4347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4347t_closed)⟩
noncomputable def c4348M : Machine 4 := unpackMachine4 1134623477
noncomputable def c4348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c4348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd0cc343f0d3c33400f10c3f03cfc000c40c0d
noncomputable def c4348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c4348tll c4348tlr
noncomputable def c4348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3e003c803f23c0f8f3323ff34f0323f0c8ff32
noncomputable def c4348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fc3cffcf3fcfcff3333fcfbf033ff0cfff33
noncomputable def c4348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c4348trl c4348trr
noncomputable def c4348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4348tl c4348tr
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4348t⟩
theorem c4348tll_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348tll.values = true := by
  decide +kernel
theorem c4348tlr_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348tlr.values = true := by
  decide +kernel
theorem c4348tl_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c4348tll c4348tlr (by decide +kernel) c4348tll_closed c4348tlr_closed
theorem c4348trl_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348trl.values = true := by
  decide +kernel
theorem c4348trr_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348trr.values = true := by
  decide +kernel
theorem c4348tr_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c4348trl c4348trr (by decide +kernel) c4348trl_closed c4348trr_closed
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4348tl c4348tr (by decide +kernel) c4348tl_closed c4348tr_closed
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 1134631477
noncomputable def c4349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f34f0cd0cf3430fc000c033f00ffc000f1
noncomputable def c4349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf0f30cfcc0f3e00fc8f03e0ccfbf033
noncomputable def c4349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4349tl c4349tr
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4349t⟩
theorem c4349tl_closed : every (GhostNGram.checkLocal c4349M c4349S 2) c4349tl.values = true := by
  decide +kernel
theorem c4349tr_closed : every (GhostNGram.checkLocal c4349M c4349S 2) c4349tr.values = true := by
  decide +kernel
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 2) c4349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4349tl c4349tr (by decide +kernel) c4349tl_closed c4349tr_closed
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 1134655477
noncomputable def c4350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4350t⟩
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 1) c4350t.values = true := by
  decide +kernel
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 1134671477
noncomputable def c4351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f2f0f8cfd00c0cfc03c7cfd
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4351t⟩
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  decide +kernel
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 11438567477
noncomputable def c4352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc330fc8c3e00c0cfc03c7c3e
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4352t⟩
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352t.values = true := by
  decide +kernel
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 16558567477
noncomputable def c4353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43f200c0cfcf0c7c3e
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4353t⟩
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353t.values = true := by
  decide +kernel
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 19118567477
noncomputable def c4354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfef0cc3f200c0cfc03c7c3e
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4354t⟩
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 1) c4354t.values = true := by
  decide +kernel
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 21678567477
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc3303c43f200c0cfcf3f3c3e
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 1) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
noncomputable def c4356M : Machine 4 := unpackMachine4 24238567477
noncomputable def c4356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfef0cc3f200c0cfc03c7c3e
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4356t⟩
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356t.values = true := by
  decide +kernel
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 25518567477
noncomputable def c4357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbc3e33f80f100c0cfc3ff03f2
noncomputable def c4357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c4357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c4357tl c4357tr
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4357t⟩
theorem c4357tl_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357tl.values = true := by
  decide +kernel
theorem c4357tr_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357tr.values = true := by
  decide +kernel
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c4357tl c4357tr (by decide +kernel) c4357tl_closed c4357tr_closed
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 5102567477
noncomputable def c4358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cfcf3f30f1
noncomputable def c4358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc33c0fbc3e30cc0cf
noncomputable def c4358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c4358tl c4358tr
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4358t⟩
theorem c4358tl_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358tl.values = true := by
  decide +kernel
theorem c4358tr_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358tr.values = true := by
  decide +kernel
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c4358tl c4358tr (by decide +kernel) c4358tl_closed c4358tr_closed
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 6382567477
noncomputable def c4359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8ffc00c0cfcf3f3ffc
noncomputable def c4359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033f0cfffeffcbc3ef3f8033
noncomputable def c4359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4359tll c4359tlr
noncomputable def c4359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff3003f3f333cfcf30fccff3
noncomputable def c4359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c4359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c4359trl c4359trr
noncomputable def c4359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c4359tl c4359tr
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4359t⟩
theorem c4359tll_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tll.values = true := by
  decide +kernel
theorem c4359tlr_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tlr.values = true := by
  decide +kernel
theorem c4359tl_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4359tll c4359tlr (by decide +kernel) c4359tll_closed c4359tlr_closed
theorem c4359trl_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359trl.values = true := by
  decide +kernel
theorem c4359trr_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359trr.values = true := by
  decide +kernel
theorem c4359tr_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c4359trl c4359trr (by decide +kernel) c4359trl_closed c4359trr_closed
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c4359tl c4359tr (by decide +kernel) c4359tl_closed c4359tr_closed
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 12782567477
noncomputable def c4360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3303cc033f3fbffef0cc3f2f0f8ffc00c0cfc03c7f3e
noncomputable def c4360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00f0fcfff3303cf0f
noncomputable def c4360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4360tl c4360tr
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4360t⟩
theorem c4360tl_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360tl.values = true := by
  decide +kernel
theorem c4360tr_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360tr.values = true := by
  decide +kernel
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4360tl c4360tr (by decide +kernel) c4360tl_closed c4360tr_closed
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 17902567477
noncomputable def c4361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fc3f200c0cfc03c7c3e
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4361t⟩
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361t.values = true := by
  decide +kernel
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 19182567477
noncomputable def c4362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc3f200c0cfc03c7c3e
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4362t⟩
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362t.values = true := by
  decide +kernel
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 21742567477
noncomputable def c4363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3fbc3e33fbc3303c4ffcfff3cfc00c0cfc0ff03f2
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4363t⟩
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  decide +kernel
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 24302567477
noncomputable def c4364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc330fcbc3e00c0cfc03c43fe
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4364t⟩
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  decide +kernel
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 25582567477
noncomputable def c4365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3ffffef0fbcfe03c403033f0ffc0fcbc33
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4365t⟩
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  decide +kernel
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 52967477
noncomputable def c4366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3f2f0f803033f00f1
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4366t⟩
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  decide +kernel
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 2616199477
noncomputable def c4367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f1c3c4cfc00c3c3030f3cfc
noncomputable def c4367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4367tl c4367tr
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4367t⟩
theorem c4367tl_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367tl.values = true := by
  decide +kernel
theorem c4367tr_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367tr.values = true := by
  decide +kernel
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4367tl c4367tr (by decide +kernel) c4367tl_closed c4367tr_closed
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 1336239477
noncomputable def c4368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff830ff0f8fcd0fcbcfe0fc4ffc03c43f000c00f033f0ccd
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4368t⟩
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  decide +kernel
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 2616239477
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fcbc3e03c403033f0ccd
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 3896239477
noncomputable def c4370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f13337ccd33f3cfc00c3c3030f00f1
noncomputable def c4370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f3fcbff2c3c83f2cfcbc3e
noncomputable def c4370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4370tl c4370tr
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4370t⟩
theorem c4370tl_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tl.values = true := by
  decide +kernel
theorem c4370tr_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tr.values = true := by
  decide +kernel
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4370tl c4370tr (by decide +kernel) c4370tl_closed c4370tr_closed
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 7736239477
noncomputable def c4371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3efcf8ccd00c0cfc03c43f2
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4371t⟩
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 1) c4371t.values = true := by
  decide +kernel
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 15416239477
noncomputable def c4372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ffbffef0f8fcd0fcbcfe3fc4cf10fc4ffc00c0cfc03c4ccd
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4372t⟩
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 1) c4372t.values = true := by
  decide +kernel
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
noncomputable def c4373M : Machine 4 := unpackMachine4 16696239477
noncomputable def c4373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f0fc8cf2f3cbc3ef3340f13337c3c00c3c3033f3c32
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4373t⟩
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373t.values = true := by
  decide +kernel
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 20536239477
noncomputable def c4374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff833ffcf83f2f0fbcfe33340f10fc4cfc00c00f03ff0fcd
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4374t⟩
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374t.values = true := by
  decide +kernel
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 21816239477
noncomputable def c4375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3efcf8ccd00c0cfc03c43f2
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4375t⟩
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  decide +kernel
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 2616279477
noncomputable def c4376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4376t⟩
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376t.values = true := by
  decide +kernel
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 3896319477
noncomputable def c4377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83cff3fbc3e03f83fe3ff43f133f4ffc00c0cfc03c43f2
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4377t⟩
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  decide +kernel
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 7736319477
noncomputable def c4378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f3ff3e0fcbc3ef3f80f133f4cfc00c03303ff0ffd
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  decide +kernel
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 9016319477
noncomputable def c4379tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xabeb05c1eb0edacd707ac3b6a95c1eb2afaa5707ac3b6b05c1eb0003cd706943b6a0025eb0003a570694000000006000038003694000f05c1a52afa80097ac
noncomputable def c4379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b6b35c16f6afacd705bd000f35c16d4edac1705bdabeb05c16f40004170281000e00256d400000032813b6a004deb2afa80137ac000095c0a04003c1705b5
noncomputable def c4379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953542305708) c4379tll c4379tlr
noncomputable def c4379trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d5eb82eb09f57ae0bac26d5e04aeb09f57812bac201dab82eb09b5780009a67d5e00026980002e05382abea004d6f4000006538201da0001238076812bac2
noncomputable def c4379trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d5e09ae15df57826b8576d5eb82e15df57ae0b85701da09ae15c000012b81f0000b82e07db5780009ce6d5e09aeb09f57826bac27d5e0002738076ae0b857
noncomputable def c4379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31812139714) c4379trl c4379trr
noncomputable def c4379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020725900733) c4379tl c4379tr
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9cd7082e095c0135ae0b025600240018000), (unpackWindows 7 3 5 0x157d4edabeaf6d5e03b40038000), c4379t⟩
theorem c4379tll_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379tll.values = true := by
  decide +kernel
theorem c4379tlr_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379tlr.values = true := by
  decide +kernel
theorem c4379tl_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953542305708) c4379tll c4379tlr (by decide +kernel) c4379tll_closed c4379tlr_closed
theorem c4379trl_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379trl.values = true := by
  decide +kernel
theorem c4379trr_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379trr.values = true := by
  decide +kernel
theorem c4379tr_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31812139714) c4379trl c4379trr (by decide +kernel) c4379trl_closed c4379trr_closed
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 2) c4379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020725900733) c4379tl c4379tr (by decide +kernel) c4379tl_closed c4379tr_closed
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 14136319477
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 15416319477
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 20536319477
noncomputable def c4382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff43f2f3f80f10fc4cfc00c03f03ff0cfd
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4382t⟩
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  decide +kernel
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 21816319477
noncomputable def c4383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83ff0fcbc3ef3f83f133f4ffc00c0cfc03c4ffd
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4383t⟩
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383t.values = true := by
  decide +kernel
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 23096319477
noncomputable def c4384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ffc3f2f0fbcfe03c4cfd00c0cfc3ff0ffd
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  decide +kernel
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 59367477
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3f83fe03c43f200c0cfc3ff3c3e
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 1342599477
noncomputable def c4386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c3c30c0f3cfc
noncomputable def c4386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fcbc3e
noncomputable def c4386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4386tl c4386tr
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4386t⟩
theorem c4386tl_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tl.values = true := by
  decide +kernel
theorem c4386tr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tr.values = true := by
  decide +kernel
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4386tl c4386tr (by decide +kernel) c4386tl_closed c4386tr_closed
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 1342615477
noncomputable def c4387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fcf0cfcf3f033cccf303c00c3c30f0f0f3c
noncomputable def c4387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2f0fbcf20fcbc32f334c3233cb3f2
noncomputable def c4387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4387tl c4387tr
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4387t⟩
theorem c4387tl_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tl.values = true := by
  decide +kernel
theorem c4387tr_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tr.values = true := by
  decide +kernel
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4387tl c4387tr (by decide +kernel) c4387tl_closed c4387tr_closed
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 1342639477
noncomputable def c4388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fc3cff330fcf03f030fc0cff3003c300f000f0000c0f030c03c0c0fc
noncomputable def c4388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2cc3343032cc0c8c3f1f0fc403f1003c700f1c0fc430cd
noncomputable def c4388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c4388tll c4388tlr
noncomputable def c4388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8f0fe3ffcbfff2cc0fbcff20ffcb0ff2f0fc80ff233fcb3ff2
noncomputable def c4388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cfcc33c33cfccf3cc0cff033cc30f00c3f030ff0c3c30cf
noncomputable def c4388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c4388trl c4388trr
noncomputable def c4388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c4388tl c4388tr
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4388t⟩
theorem c4388tll_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tll.values = true := by
  decide +kernel
theorem c4388tlr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tlr.values = true := by
  decide +kernel
theorem c4388tl_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c4388tll c4388tlr (by decide +kernel) c4388tll_closed c4388tlr_closed
theorem c4388trl_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388trl.values = true := by
  decide +kernel
theorem c4388trr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388trr.values = true := by
  decide +kernel
theorem c4388tr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c4388trl c4388trr (by decide +kernel) c4388trl_closed c4388trr_closed
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c4388tl c4388tr (by decide +kernel) c4388tl_closed c4388tr_closed
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 1342663477
noncomputable def c4389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3233f7cfdc3c7c3103c7c3d33f00fcc3f003c00c3c30c0f3cfc
noncomputable def c4389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cff3fbc3e33fbff2cfc8ff230f80cf
noncomputable def c4389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4389tl c4389tr
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4389t⟩
theorem c4389tl_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tl.values = true := by
  decide +kernel
theorem c4389tr_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tr.values = true := by
  decide +kernel
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4389tl c4389tr (by decide +kernel) c4389tl_closed c4389tr_closed
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 1342679477
noncomputable def c4390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f000fc0c3f0003c000c3c0303c0c0c03c
noncomputable def c4390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cb30fd0c0c8f0f1c0ff000f1c03c430fd
noncomputable def c4390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c4390tll c4390tlr
noncomputable def c4390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c33feccff8f03ec0fc8c3f20c0f830fe
noncomputable def c4390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3c0fcfc3f3c03cfc033c30cfcc33f03cf
noncomputable def c4390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c4390trl c4390trr
noncomputable def c4390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4390tl c4390tr
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c4390t⟩
theorem c4390tll_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390tll.values = true := by
  decide +kernel
theorem c4390tlr_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390tlr.values = true := by
  decide +kernel
theorem c4390tl_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c4390tll c4390tlr (by decide +kernel) c4390tll_closed c4390tlr_closed
theorem c4390trl_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390trl.values = true := by
  decide +kernel
theorem c4390trr_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390trr.values = true := by
  decide +kernel
theorem c4390tr_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c4390trl c4390trr (by decide +kernel) c4390trl_closed c4390trr_closed
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 2) c4390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4390tl c4390tr (by decide +kernel) c4390tl_closed c4390tr_closed
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 1342695477
noncomputable def c4391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70f133f7ffccff0ffc03c7cfcc3f0cfcc0f0030f0c003c03f03fc
noncomputable def c4391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3fcfef0f8cfeffc83f2cfc8ff230f80cf
noncomputable def c4391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4391tl c4391tr
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4391t⟩
theorem c4391tl_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tl.values = true := by
  decide +kernel
theorem c4391tr_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tr.values = true := by
  decide +kernel
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4391tl c4391tr (by decide +kernel) c4391tl_closed c4391tr_closed
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 1342719477
noncomputable def c4392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30cb0f1f3f00f133f40fcc3f003c00c3c30c0f0cfc
noncomputable def c4392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc3e033fff2cfc8ff230fb0cf
noncomputable def c4392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4392tl c4392tr
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4392t⟩
theorem c4392tl_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tl.values = true := by
  decide +kernel
theorem c4392tr_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tr.values = true := by
  decide +kernel
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4392tl c4392tr (by decide +kernel) c4392tl_closed c4392tr_closed
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 2622575477
noncomputable def c4393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2f0fb0f1c037cfc00c0cfc03c43f2
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4393t⟩
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  decide +kernel
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 2622615477
noncomputable def c4394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8ccf03343f2f0f80f1c03433000c0c3033f330d
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4394t⟩
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  decide +kernel
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 2622695477
noncomputable def c4395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c4395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333fc3e0ff73fd0fcbcfe
noncomputable def c4395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4395tl c4395tr
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4395t⟩
theorem c4395tl_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395tl.values = true := by
  decide +kernel
theorem c4395tr_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395tr.values = true := by
  decide +kernel
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4395tl c4395tr (by decide +kernel) c4395tl_closed c4395tr_closed
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 2622711477
noncomputable def c4396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c03d0cff0f3fcfcff030fc3c3f0f03c000c3f030fc0f3f0fc
noncomputable def c4396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbc3fdfc0c830f2fc3f403fd303f7c0fd3c3f4c3fd
noncomputable def c4396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c4396tll c4396tlr
noncomputable def c4396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f833fe3c0fbf03e3c3f83ff23ffcbf3f20cfc8f3f203fcbfff2
noncomputable def c4396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcffc33c33cffcff830cf3c33cf3cf
noncomputable def c4396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c4396trl c4396trr
noncomputable def c4396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4396tl c4396tr
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4396t⟩
theorem c4396tll_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396tll.values = true := by
  decide +kernel
theorem c4396tlr_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396tlr.values = true := by
  decide +kernel
theorem c4396tl_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c4396tll c4396tlr (by decide +kernel) c4396tll_closed c4396tlr_closed
theorem c4396trl_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396trl.values = true := by
  decide +kernel
theorem c4396trr_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396trr.values = true := by
  decide +kernel
theorem c4396tr_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c4396trl c4396trr (by decide +kernel) c4396trl_closed c4396trr_closed
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 2) c4396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4396tl c4396tr (by decide +kernel) c4396tl_closed c4396tr_closed
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 4094567477
noncomputable def c4397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3e330c3f200c0cfc03c703e
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4397t⟩
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  decide +kernel
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 4734567477
noncomputable def c4398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3e33cc3f200c0cfc03c703e
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4398t⟩
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  decide +kernel
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 4926567477
noncomputable def c4399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe0fcb03ef0f8ffc03c4cfc00c03f00ff03f1
noncomputable def c4399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf3ffbffef3f83fecff8cf3
noncomputable def c4399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4399tl c4399tr
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4399t⟩
theorem c4399tl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tl.values = true := by
  decide +kernel
theorem c4399tr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tr.values = true := by
  decide +kernel
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4399tl c4399tr (by decide +kernel) c4399tl_closed c4399tr_closed
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 5054567477
noncomputable def c4400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03ef0f80f100c0cfc3ff03f2
noncomputable def c4400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf30ffb3fefff83f3
noncomputable def c4400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4400tl c4400tr
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4400t⟩
theorem c4400tl_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tl.values = true := by
  decide +kernel
theorem c4400tr_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tr.values = true := by
  decide +kernel
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4400tl c4400tr (by decide +kernel) c4400tl_closed c4400tr_closed
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 5118567477
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0fbc3e03f80f100c0cfc3ff03f2
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf30ffb3fefff83f3
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 5246567477
noncomputable def c4402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fff2f0fb00fcfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4402t⟩
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  decide +kernel
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 5438567477
noncomputable def c4403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fff2f0fb00fcfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4403t⟩
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403t.values = true := by
  decide +kernel
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 5566567477
noncomputable def c4404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf100fc800f10c3c40cf133cc030fc000c0c03003cc03cfc
noncomputable def c4404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc00f33c3c30cfc0f0c0fc33fcf803fec000f0fc3
noncomputable def c4404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c4404tl c4404tr
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c4404t⟩
theorem c4404tl_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404tl.values = true := by
  decide +kernel
theorem c4404tr_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404tr.values = true := by
  decide +kernel
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c4404tl c4404tr (by decide +kernel) c4404tl_closed c4404tr_closed
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 5758567477
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fb3f23fcbff203c70f100c0cfcf3f03f2
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333c00fc00cc03f00f00f
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 6078567477
noncomputable def c4406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333cc33f0f8033f0ccff20fcb3f203c403033f3cfcc3c7ff2
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4406t⟩
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  decide +kernel
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 6206567477
noncomputable def c4407tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfffe04ee3d000000032813ffe04ee3d007f813b8f4c5be04ee3d2dff813b8f43bac00277800770009dd8b498002778000380038940000000060000076a9180000f548e253eeb0009de0
noncomputable def c4407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1fe9df7eeb16fa77dfba00009df6a78078800058e01e3daa5638003a77dfba00000194e0adf7013bed9ffdc04efb64077013bed9c5a404efac4003813beb93fdc04efb640002465382
noncomputable def c4407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89272961) c4407tll c4407tlr
noncomputable def c4407trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3badbed709c0770000b2fb498000309dd6c00004830001bed520feeb0000c273bac000120edf880095eeffe200257bad8b277dfcab7fe9df7eebfffa77dfba3fe200257ba4cc0000483
noncomputable def c4407trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3169000966fb62c04ee5dc003d52b747b7fe04add1ffff812b74775b09df6d5c07f812b747c5be04add1c07776a9b2fb7dc0026cbfff70009b2f000e002dd1cfff812b747
noncomputable def c4407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1097095748399) c4407trl c4407trr
noncomputable def c4407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099418820538) c4407tl c4407tr
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4efa04ef7daf6a90013548c0018000), (unpackWindows 17 3 5 0x7fffb7fe7fff16f80ff75b16c5beeb1dd6c5a5ffbadf71fee01dd69300038000), c4407t⟩
theorem c4407tll_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407tll.values = true := by
  decide +kernel
theorem c4407tlr_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407tlr.values = true := by
  decide +kernel
theorem c4407tl_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89272961) c4407tll c4407tlr (by decide +kernel) c4407tll_closed c4407tlr_closed
theorem c4407trl_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407trl.values = true := by
  decide +kernel
theorem c4407trr_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407trr.values = true := by
  decide +kernel
theorem c4407tr_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1097095748399) c4407trl c4407trr (by decide +kernel) c4407trl_closed c4407trr_closed
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 2) c4407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099418820538) c4407tl c4407tr (by decide +kernel) c4407tl_closed c4407tr_closed
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 6270567477
noncomputable def c4408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00cfff2f0fb00fcfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4408t⟩
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  decide +kernel
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 6398567477
noncomputable def c4409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3fbffeffcb3f23fcbc3ec3c7ffc03c7cfc00c0cfc3ff03f2
noncomputable def c4409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03fff3003f3f3c3cc3f33fcc0cf
noncomputable def c4409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c4409tl c4409tr
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4409t⟩
theorem c4409tl_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tl.values = true := by
  decide +kernel
theorem c4409tr_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tr.values = true := by
  decide +kernel
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c4409tl c4409tr (by decide +kernel) c4409tl_closed c4409tr_closed
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 7742575477
noncomputable def c4410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fcf0cfcf3f033cccf303c00c3c30f0f0f3c
noncomputable def c4410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2f0fbcf20fcbc32f334c3233cb3f2
noncomputable def c4410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4410tl c4410tr
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4410t⟩
theorem c4410tl_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tl.values = true := by
  decide +kernel
theorem c4410tr_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tr.values = true := by
  decide +kernel
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4410tl c4410tr (by decide +kernel) c4410tl_closed c4410tr_closed
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 7742583477
noncomputable def c4411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c700d00c4cfcf3f00f13cf033cccf0c3c00c3c30f0f3f3c
noncomputable def c4411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2f0f8cf2f3c80f2f337c32c3c83f2
noncomputable def c4411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4411tl c4411tr
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4411t⟩
theorem c4411tl_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tl.values = true := by
  decide +kernel
theorem c4411tr_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tr.values = true := by
  decide +kernel
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4411tl c4411tr (by decide +kernel) c4411tl_closed c4411tr_closed
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 7742599477
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337f3c33f00f1f0f033c00c0c30f0c0f3c
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccff3c83f2f337c3233cbc3e
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 7742615477
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333fcf2f337c3233c83f2
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 7742623477
noncomputable def c4414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cf3c3ff000c3c30fcc0c3c
noncomputable def c4414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f1f3f0ffcfff000d
noncomputable def c4414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4414tll c4414tlr
noncomputable def c4414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f233cbcf2ff37c323337ccd3f37f32
noncomputable def c4414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fcfeffcbc3efcfbffe
noncomputable def c4414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4414trl c4414trr
noncomputable def c4414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4414tl c4414tr
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4414t⟩
theorem c4414tll_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tll.values = true := by
  decide +kernel
theorem c4414tlr_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tlr.values = true := by
  decide +kernel
theorem c4414tl_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4414tll c4414tlr (by decide +kernel) c4414tll_closed c4414tlr_closed
theorem c4414trl_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414trl.values = true := by
  decide +kernel
theorem c4414trr_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414trr.values = true := by
  decide +kernel
theorem c4414tr_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4414trl c4414trr (by decide +kernel) c4414trl_closed c4414trr_closed
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4414tl c4414tr (by decide +kernel) c4414tl_closed c4414tr_closed
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 7742631477
noncomputable def c4415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c8f0cdfc33400f10c3f03cfc033c4f33c00cf0333c3c0f00030fc0c00330fc0f3f33c
noncomputable def c4415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccf0c33cf33efccf80ccf3c0fbfcf200fc83cf23c3cbf0f23f3c8333e
noncomputable def c4415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c4415tl c4415tr
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c4415t⟩
theorem c4415tl_closed : every (GhostNGram.checkLocal c4415M c4415S 2) c4415tl.values = true := by
  decide +kernel
theorem c4415tr_closed : every (GhostNGram.checkLocal c4415M c4415S 2) c4415tr.values = true := by
  decide +kernel
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 2) c4415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c4415tl c4415tr (by decide +kernel) c4415tl_closed c4415tr_closed
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 7742639477
noncomputable def c4416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c4416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37ffc33f3cfc3ff00f1
noncomputable def c4416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4416tll c4416tlr
noncomputable def c4416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc8ff2ffc8cf2f0c8f32fccbcf2
noncomputable def c4416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff3fbffe0c3ff0f
noncomputable def c4416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4416trl c4416trr
noncomputable def c4416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4416tl c4416tr
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4416t⟩
theorem c4416tll_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tll.values = true := by
  decide +kernel
theorem c4416tlr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tlr.values = true := by
  decide +kernel
theorem c4416tl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4416tll c4416tlr (by decide +kernel) c4416tll_closed c4416tlr_closed
theorem c4416trl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416trl.values = true := by
  decide +kernel
theorem c4416trr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416trr.values = true := by
  decide +kernel
theorem c4416tr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4416trl c4416trr (by decide +kernel) c4416trl_closed c4416trr_closed
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4416tl c4416tr (by decide +kernel) c4416tl_closed c4416tr_closed
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 7742655477
noncomputable def c4417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333fcf2f3f7c3233c83f2
noncomputable def c4417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4417tl c4417tr
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4417t⟩
theorem c4417tl_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417tl.values = true := by
  decide +kernel
theorem c4417tr_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417tr.values = true := by
  decide +kernel
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4417tl c4417tr (by decide +kernel) c4417tl_closed c4417tr_closed
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 7742663477
noncomputable def c4418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c4418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31f3f0ffcfff00f1
noncomputable def c4418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4418tll c4418tlr
noncomputable def c4418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbcf20fc8ff2f0cbf32f3f4ffdfff4cf2
noncomputable def c4418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c4418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4418trl c4418trr
noncomputable def c4418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4418tl c4418tr
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4418t⟩
theorem c4418tll_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tll.values = true := by
  decide +kernel
theorem c4418tlr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tlr.values = true := by
  decide +kernel
theorem c4418tl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4418tll c4418tlr (by decide +kernel) c4418tll_closed c4418tlr_closed
theorem c4418trl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418trl.values = true := by
  decide +kernel
theorem c4418trr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418trr.values = true := by
  decide +kernel
theorem c4418tr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4418trl c4418trr (by decide +kernel) c4418trl_closed c4418trr_closed
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4418tl c4418tr (by decide +kernel) c4418tl_closed c4418tr_closed
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 7742671477
noncomputable def c4419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333fcf2f3f7c3233c83f2
noncomputable def c4419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4419tl c4419tr
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4419t⟩
theorem c4419tl_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419tl.values = true := by
  decide +kernel
theorem c4419tr_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419tr.values = true := by
  decide +kernel
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4419tl c4419tr (by decide +kernel) c4419tl_closed c4419tr_closed
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 7742679477
noncomputable def c4420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3c33f3c3c00c3c3030f033c
noncomputable def c4420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0fbc0f333fcf2f3f7c3233c83f2
noncomputable def c4420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4420tl c4420tr
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4420t⟩
theorem c4420tl_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tl.values = true := by
  decide +kernel
theorem c4420tr_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tr.values = true := by
  decide +kernel
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4420tl c4420tr (by decide +kernel) c4420tl_closed c4420tr_closed
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 7742695477
noncomputable def c4421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc3c3c0cf3f3000c3c300cc3cf0
noncomputable def c4421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfdf3f4ffc33f3cfc0ff3ffc
noncomputable def c4421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4421tll c4421tlr
noncomputable def c4421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e3fcbff2f0fbcf2f0cbf3233c83f2
noncomputable def c4421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c4421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4421trl c4421trr
noncomputable def c4421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4421tl c4421tr
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4421t⟩
theorem c4421tll_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tll.values = true := by
  decide +kernel
theorem c4421tlr_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tlr.values = true := by
  decide +kernel
theorem c4421tl_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4421tll c4421tlr (by decide +kernel) c4421tll_closed c4421tlr_closed
theorem c4421trl_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421trl.values = true := by
  decide +kernel
theorem c4421trr_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421trr.values = true := by
  decide +kernel
theorem c4421tr_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4421trl c4421trr (by decide +kernel) c4421trl_closed c4421trr_closed
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4421tl c4421tr (by decide +kernel) c4421tl_closed c4421tr_closed
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 7742703477
noncomputable def c4422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd03c4ffcfff03f133f0f3cfcf3c3c00c3c300cf3cfc
noncomputable def c4422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fcfefffbccfffc83f23fc8cf2fff7c32f3cbc3e
noncomputable def c4422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4422tl c4422tr
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4422t⟩
theorem c4422tl_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tl.values = true := by
  decide +kernel
theorem c4422tr_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tr.values = true := by
  decide +kernel
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4422tl c4422tr (by decide +kernel) c4422tl_closed c4422tr_closed
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
