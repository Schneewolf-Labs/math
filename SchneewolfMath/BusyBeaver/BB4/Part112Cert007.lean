import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c956M : Machine 4 := unpackMachine4 18701905217
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x52480000c09b520000302e4da033f35404500cfca5d4da033f3548aa80cf8e50000000c8048a480002019b6a00008066da8006790000000006008a480067900000fcd9e4000066cf201
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd4f8033e79f93e00cf9e722b4033e71d5a980066bf9f260019afc04519f9adbd4da0002a6c04519f1d560114000120e7c999f9e36000867e6ca95a999f9e360008fcd94fb9368000a9b
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19f97e6c033c0030000), (unpackWindows 12 3 5 0xe4f9a9f08ad4db59f26ad4f936ea6d011445240020000), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 21261905217
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd003040cc103f0403f0000c0303003cc03001
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003300fcc0f0e3000803c20003803ce
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 22541905217
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0330403c1003f43001000c0303003cc000c1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000cc03f3000fc00ce00f08000e03c3803ce
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 23821905217
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc003300fcc0f0e00f08000e00f3830fd0330400fd0c00400300c0c00f3000304c002
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 25101905217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc003300fcc0f0e00f08000e00f3830fd0330400fd0c00400300c0c00f3000304c002
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 8461913217
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03cf03c38c002000380033003f400c1033040f30000c030300c00430fd
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 11021913217
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc002033f43cfd003f400c10cf0430fd0f0043f300c0040c30000c030300f0c03f01
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfc303f0f0f00fcc0c3303ccf000f333380c0e30338c3c203c08cf02000380033
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 21261913217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f43f000c0c3003c0c01
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc3cec00800e0338033
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 23821913217
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0330400fd0c3f43001000c0303003cc000c1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff00fcc0ff300ffc0f0e300080fc2000380033
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 21262593217
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e03370cdc0c80ce
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 782609237
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc1030303001003043330000c3303000cc0000c
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300c380033003ccc0320cc34c0cd03334000e
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 782609257
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c03030333000033000c00cc30330000c03030cc0c0c330
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc13330700c1303040cc10c00403010cc3000013000400c1
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199692) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003cb0ccd000cb0032c0334c0cd0c034330d003340ccd
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc00f3c03cc0cf3c0c38c30e0003b000e00c380033
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199692) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 782609277
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3a26400035dc0050e7117118852038370c89b2080e0033226c01438370c89b2080e0dc3226c00011c4e47ce04389003713103a26400dc44a19287000003000000000000c009107000003003a26400002831480e0033226c
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x52081171180e6082045c4603900051171180e6264a0000dc1d0043837139094052045c4603900001391f50444389000004010000000031005480e0d77118882039c45c4620050e0d7711888203835dc4620e2440000dc1d
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360701840789896) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x100000383a03a20000d9323891000001c0943a20035dc6580e8800d77196264a0000070250e8837117195439b00370c4d80e6c0003317608205dc4603901481771180e548205dc4603980e6c00dc311603a20dc45c65
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8203800d76dcc050e0dc4db938203837116dcc010e000009035203837116dcd480e0035db738208035dc391805200d770e465208035dc3919482071170e4680e8800dc64c8052071170e4682081c45c3918001471390e7e
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355838044084530) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 87472496697) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1c4e40d771c45c0037000d70dc4c37110000c0000), (unpackWindows 16 3 6 0x80e8943a282081482001480e89900052080e52038050e0043a264a10e24e244000100000), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360701840789896) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355838044084530) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 87472496697) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 782609297
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c0ccc0000cc00330330000c3303000cc0c330
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3070cc13330430c10c00400c1c03040cc1
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199692) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc38000e3003b0ccd0cc34c0cd03334c032
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00f3033cc033330c380033c00cc00f3
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199692) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 782609337
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x55a7400002911839500a817680006205e894e00004897a25380006225e894e156930000112800062032694e1569d00000a0c0000000000c0091070000030010e2400e25c40001888c9a538
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1839500a81a3160e5400e268c400005e8958113891000038874010e0e25e82501839188c99f043890000040139568000a81d0060e2a03267c01838388c99f000000000c401
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426150968465256) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x39568000a4e08e55a0000dd8a000017a256184e244000007020001000003839839f00388c5d60e7c04623174060e4625e8553956800118934060e2a05e85560e7c02a03174000032695861
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x60e0e25dfa30183918977e8c060e0e23159b01839188c566c060e2a05dfa30006225e83a58010e000009030006203263a58001888c98e960006205e83a58060e2a03159b
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 252174710103434) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426150968465969) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x225e8817a2232680c9804620038802a04625c38972a05c001146230388c2a030000a0000c0000), (unpackWindows 9 3 6 0xe55a00061839501838010e10e24e244000100000), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426150968465256) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 252174710103434) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426150968465969) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 782609357
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3091000036074010c0d84602510c240000100400000000c40100001181b4844000461181b3001230360a79704309003611100000000000c0091070000030049c3c00d854a0001261561170
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x123036155d8c048c0d84578300049846031b8049c0d828f7a004300000240cc24400000702000100000303800005584524901270361560f5231700360a4548c5c00d82954001261560c46
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 78931008561) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x6118185580036036150d844360a0000c0000), (unpackWindows 8 3 6 0x1270001201230010c10c24c244000100000), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 78931008561) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 782609377
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x119652b95000029f68c80118a52b95000029f6890000000006012438000180231201da2400025a3ecb0
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6248000ec740003ed120100011f664448c480002010136a529fc004dd94a7f004b63b29fc00000003201
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78935535188) c972tll c972tlr
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4983b46bec046294fadb0119653eb6c0095a3e666002565736c800229f66460118000120c002000060e0025653edb58920000382932a01d95148caa94a53d232b65294f48ca8eca53d0008a53edb4002295cdb2
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18806021925) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168f94fb00761da3653d4a78ecab294a5280018000), (unpackWindows 7 3 5 0x48126008c2312c4900020000), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78935535188) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18806021925) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 782609397
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x431568a8190048c55a2a06400430368a8190049f5556913800001a4624520048c0da2a0640127c355a44e0000469189d300047c355a44e04309003691100000000000c0091070000030000001a4624440011f55569138
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x48c64355a2914431955568a4548c6400da2914010c0da4622510c6400da291443190d568a4500001189d484400000000c4010000118911005f397555555687ce5c00d555a1f3970d55556810c2400001004c2440000da1d
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 549304842376552) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3091000001c08000400000c0e0047d568a3a04011f0da28e810127c368a3a04049f55a28e8100011569189f447ce55555a5d49f395555697447ce0d555a5d11f3800d5697527ce00355a5d49f3835556974001255a4627d
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4315691662c048c55a4598b004303691662c000468a81f3300049a2a07ccc048c0da4598b00049a46231d927ce5556972a00011a462311927ce0d56972a49f3800da5ca847ce0d56972a11f39555a5ca8010c00000903
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 78950092412714) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320066689600069) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1a46255568355a0036955550d55400d555a44369155a28368a0000c0000), (unpackWindows 11 3 6 0x49f0047c001249f3847ce01230010c10c24c244000100000), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 549304842376552) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 78950092412714) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320066689600069) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 782609437
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33040c3c0c00400c100cc03330000c03030cc0c0003c
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc030e000cc00f303334c0320cc3400cd30334000e
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 782609457
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c030f30c3cc00f0f330000f3303c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3304ccc13c30430c1cc3040cc100304f0010cc07333c30cf3c33c0c00700c1
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c032cf334c032f33370ccd333343ccdf0334330d30334fcc10f3073cc10c0340ccd
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf0cf3003cc0033c00cf00f330c38030ec0c38c00e333c8000ef003bc30e
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 782609477
noncomputable def c976tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c333303ccc3f330fc0c00330000c330303c0c03330
noncomputable def c976tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c030f0cc3cf30f0f03c000f0c03cf00f3f03c
noncomputable def c976tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c976tlll c976tllr
noncomputable def c976tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fc03cf0cf3cf3cf0f33cf0cf0333ccccf3f33c
noncomputable def c976tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdcc034330dccc340cc10c007300100304300d
noncomputable def c976tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c976tlrl c976tlrr
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c976tll c976tlr
noncomputable def c976trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd33337cccd0f337f0cd0c33730cd3c3340ccd
noncomputable def c976trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33332cc0cbf0320ccc8c032ff33433cdccf343032
noncomputable def c976trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c976trll c976trlr
noncomputable def c976trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f23f3cbfcf20cfc83cf2cc3c8f0f2fc3cb3cf2
noncomputable def c976trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003cfc0f3033cc0033fc038030efcc3bc033
noncomputable def c976trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c976trrl c976trrr
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c976t⟩
theorem c976tlll_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlll.values = true := by
  decide +kernel
theorem c976tllr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tllr.values = true := by
  decide +kernel
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c976tlll c976tllr (by decide +kernel) c976tlll_closed c976tllr_closed
theorem c976tlrl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlrl.values = true := by
  decide +kernel
theorem c976tlrr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlrr.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c976tlrl c976tlrr (by decide +kernel) c976tlrl_closed c976tlrr_closed
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trll_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trll.values = true := by
  decide +kernel
theorem c976trlr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trlr.values = true := by
  decide +kernel
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c976trll c976trlr (by decide +kernel) c976trll_closed c976trlr_closed
theorem c976trrl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trrl.values = true := by
  decide +kernel
theorem c976trrr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trrr.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c976trrl c976trrr (by decide +kernel) c976trrl_closed c976trrr_closed
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 782609497
noncomputable def c977tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330f0cc033303ccc30330000c3303000cc0c330
noncomputable def c977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3cc30f03c3c3f0f3f03cc00f0303c3c0f00c3c
noncomputable def c977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c977tlll c977tllr
noncomputable def c977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13c007f00100307f33cc0cf0333c3ccf03001
noncomputable def c977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3043cc13f304ccc1fc3040cc1c3307ccc1
noncomputable def c977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c977tlrl c977tlrr
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c977tll c977tlr
noncomputable def c977trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccd30337c0cd03334f30d3c037f00d0cc37f30d
noncomputable def c977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ef0038030ec0c3bc0323f337fccd300c8000e
noncomputable def c977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c977trll c977trlr
noncomputable def c977trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ccccf333fccccf033000cf00330c0cff033
noncomputable def c977trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cc3cf33f3cc0cf30c3ccf0f3fc3cf0cf3
noncomputable def c977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c977trrl c977trrr
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3c3f0cc00), c977t⟩
theorem c977tlll_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlll.values = true := by
  decide +kernel
theorem c977tllr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tllr.values = true := by
  decide +kernel
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c977tlll c977tllr (by decide +kernel) c977tlll_closed c977tllr_closed
theorem c977tlrl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlrl.values = true := by
  decide +kernel
theorem c977tlrr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlrr.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c977tlrl c977tlrr (by decide +kernel) c977tlrl_closed c977tlrr_closed
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trll_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trll.values = true := by
  decide +kernel
theorem c977trlr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trlr.values = true := by
  decide +kernel
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c977trll c977trlr (by decide +kernel) c977trll_closed c977trlr_closed
theorem c977trrl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trrl.values = true := by
  decide +kernel
theorem c977trrr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trrr.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c977trrl c977trrr (by decide +kernel) c977trrl_closed c977trrr_closed
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 782609557
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x49829f70c4010c0d8460255d4303611809400004606d21150c240000100400000000c4013091000036075748c0d829f5c3975184606cc0048c0d829f5c50c2400d844400000000003002441c00000c004309003611100001184606cc0430900000401
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1748c0d84578349c3800d85cac048c0d845783004300000240c049c0d828e7e5d270360a39f9750c0000090300049846031b8000400000c0e3975000003039c3970000d46148c5c00d82915c3974606d2513091000001c08e5d261180c6e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 252691727506481) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x6118000d80d844360a0000c0000), (unpackWindows 16 3 6 0x5d270049c70e5ce5d439748001249c39750c5d230048c00431430910c24c244000100000), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 252691727506481) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 782609597
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc2440000d81d004303611809400000000c40100049828e7dd043090000040100001181b4844000461181b3000000a38e7d504309003611100000000000c0091070000030000000e38e7c90048c0d829f5c
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xa39f552c048c0d845783004300000240c000038e7c90300049829f74ccc244000007020001000003038000928e38e7d01274360a39f4001560a38e7d00024e38e39f4001261180c6e
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320056671472197) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1846000360361138e38a38e60a38360a0000c0000), (unpackWindows 7 3 6 0x1201230010c10c24c244000100000), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320056671472197) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 782617237
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c04c0c00c303030c0c01
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c800ec03b03233040cdc3340f2
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 782617257
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0700100c0c303030c01
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f2003b03203370cd00c80f2
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 782617277
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f2003b03203370cd03c80c1cc04f01300403030c0c0c0c070c1
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 782617297
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cc0f203370cdc0cb0f2
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 782617337
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c07301003300c00c303030c0c0c
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f2003b00ec337032c304cc103340f2
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 782617377
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380f203370cdc0cb0f2
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 782617457
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c04c0100c0c3030f3c01
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f2003b032c3040cdc3340f2
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 782617477
noncomputable def c987tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x130ad9d69b8aaea01da6e130a80769b8aaeb675a6e2aba800058c000000006012438000180aace000060130a800058c
noncomputable def c987tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23120000806abada765cc4c2b69d9732abad9d65cc4c2b69da6e2aba80765cc4c2a01d973130ad9d65cc
noncomputable def c987tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c987tlll c987tllr
noncomputable def c987tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada7672d4c2a01d9cb6abad9d672d4c2b6759cb61558003b1d231201da0458920003b1d5d56000ec76aba807672d
noncomputable def c987tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6260eb3ad55755baceb558556eb3ad561558eceb552313675a1048c4da768415d563b3ad558980eceb55
noncomputable def c987tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308583487277) c987tlrl c987tlrr
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c987tll c987tlr
noncomputable def c987trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755ced3b555d56eb4ed56155bad3b556260eb4ed561558ed3b5585573b3ad558984eceb555d563b4ed558980ed3b55
noncomputable def c987trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6260000eb697558003ada8556000eb6a155800038262613b4ed5589200003825d560000e08002000060e
noncomputable def c987trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776619861) c987trll c987trlr
noncomputable def c987trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada62613b3ab6a155baceada85563b3ab698980eceada5d56eb3ab698983aceada
noncomputable def c987trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118000120e155ced3ada62613b4eb698983ad3ada62603b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c987trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c987trrl c987trrr
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 10 3 5 0x130ad57562600232155aeab2312c4900020000), c987t⟩
theorem c987tlll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlll.values = true := by
  decide +kernel
theorem c987tllr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tllr.values = true := by
  decide +kernel
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c987tlll c987tllr (by decide +kernel) c987tlll_closed c987tllr_closed
theorem c987tlrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrl.values = true := by
  decide +kernel
theorem c987tlrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrr.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308583487277) c987tlrl c987tlrr (by decide +kernel) c987tlrl_closed c987tlrr_closed
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trll.values = true := by
  decide +kernel
theorem c987trlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trlr.values = true := by
  decide +kernel
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776619861) c987trll c987trlr (by decide +kernel) c987trll_closed c987trlr_closed
theorem c987trrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrl.values = true := by
  decide +kernel
theorem c987trrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrr.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709510874) c987trrl c987trrr (by decide +kernel) c987trrl_closed c987trrr_closed
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514723034) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581832021) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 782617497
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c04c0100c0c3030f3c01
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3c800e00cf032c3040cdc3340f2
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 782625217
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3334c0d03070c10334ff0ffc0cf000c0c30f3c0c01
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcf30ec03830e00cf3323ccb032cf34fcd0cc800e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 782633217
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cc1f3040c100c0c3030070c1
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc033c0c800ec038333
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 25102673217
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38033fff7cfd3ff7032c3f70c103f4c0100c0c300304cfd
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 3342689217
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc1c304c0103043c13fc03f0cfc00f000c0c30c3c0001
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc3cecf3800f033b032003b3fdc3f43fd00cb0ce
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 4622689217
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f73c1c3043c13f04ff030043f000c0c30cfc00c1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcf38033003c0cec33b032cff403200383ce
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 5902689217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04ff030043f000c0c30cfc00c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcf38033003c0cec33b0320ff73fd00383ce
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 11022689217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdcf070c10f04fc130073f03fc0cf000c0c300fc00c1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc3cecf3800f033b332003b032cff40320ccb0ce
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 12302689217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fdcf04cc10f04fc10304ff030043f000c0c30cfc30c1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcccf0330ccc00fcf3b0ce0f3b00ec0c800e0338033
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 17422689217
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d9ae6aa1ca8e6b9aa8001d7ae6aa1ca8deb9aa88aa37ae6aa00024db7aa872a336deaa08a480736900000000060124380001808a9201cda422a8cdb7aa8
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x151536f5cc503955cd73155150e6dba500015cd5ce40e536f5cc50000dbd5c45492000399d229200008062a480002010000000c8040450e6dba5
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381801298600) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca8deb95568aa37ae5559ca8cdb75568aa336dd5580075eb955672a201cd4da2a8807353652480000e08002000050e8aa200014380074db7556
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe557358e754555cd639d5150e6d8df0394dbd639d51536f58e75454000120d51500038cf72a39ae555a2a8e6b95560114000120c0e50e6d8df
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986762070) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448837602501) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66b9bd7336deb9ab6f500e639b40018000), (unpackWindows 11 3 5 0x11545ca8800e5454072804545492292a4900020000), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381801298600) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986762070) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448837602501) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21262689217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c130040c10f043f0cfc00f000c0c30c3c0ff0
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0330f3b3ce00fc00e033b3fdc3f43fdc0cb0ce
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 22542689217
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04ff030043f000c0c30cfc00c1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffcf3803300fc0cec33b0320ff73fd00383ce
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 2062697217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ce00cc00ec3f70320338fc10f073c1030403030c0c01c3040fd
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 3342697217
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c0c3000040c1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ce00cc00ec3f4032c0c80ce
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 4622697217
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ce00cc00ec3f4032c0c80ce
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 5902697217
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ce00cc00ec3f70320338fc10f073c1030403030c0c01c3040fd
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 8462697217
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0100c303030c00c1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b0ce00cc00e03f70fdc0cb00e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 9742697217
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c0c300004c01
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b0ce00cf03203f70fd00c800e
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 11022697217
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ce00cc00ec3f4032c0c80ce
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 12302697217
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cc0cec3f7032003b0ce
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 14862697217
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ce00cc00ec3f70320338fc10f073c1030403030c0c01c3040fd
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 16142697217
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ce00cc00ec3f70320338fc10f073c1030403030c0c01c3040fd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 17422697217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb3fdc0c8cfd03f70fd0ff73c1c3043c1300403030c3c300304fc1
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f383cecf3b0ce30380ce3338033
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 18702697217
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030040c1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc33803330cc00e03f70fdc0c80ce
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 21262697217
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e03f70fdc0c80ce
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 22542697217
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ce00cc00ec3f70320338fc10f073c1030403030c0c01c3040fd
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 25102697217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f040c100c0c3030070c1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00cc0f3c3cc0cec3f7032003b0ce
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 782705237
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c010304ccc00c0c30c033ccc
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff2003b3f2c3f70320fc8ff2
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 782705257
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4c0103070c13333ccc00c0c30f033001
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffc800ef3c83f200cb03233cb3f2
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 782705277
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330c01
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec038ff2c0c83f2cfcbff2
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
