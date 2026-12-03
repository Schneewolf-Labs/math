import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c958M : Machine 4 := unpackMachine4 1141113247
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c303c0cf00fc003030c00000c003c00cc0
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f70c10f073c10c073013f30001c004f01
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc833203cb0f20ff73fd0cf733dc3f4032
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3fe0cf80fec3f80f3
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 1141113267
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30fc03030f0c33003c00000c003c033c0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4fc100f703d3c043c1c004301cc073c1
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f2c0f80f2c3c83f2c0c83320ff73fd00cb332
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf30fcf3f3cff80f303fb0fe0ffb0f3
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1141113467
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe003cc03f2000f400323c0f8000103c0403c00000030000c3f003c1
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1147513227
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x730cc3c333f0cc30033c00c0000300000c00030cc
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1f0f0433c1ccf0703c130007c00100f04c3c1
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8c3f2f0fc833f2c00c803f2000f7003d000cb03f2
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3003cf00f3303ccc0fefcfc800fec03fbc0fe
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1147513247
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0f0403dc0f4fcc0000c003330001
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc0fecff40320fc83fe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 1147513467
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83c100f4ffc0000c0033f0001
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfef0f80fe33f83fe
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1153913227
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0004003dc0007f0cc00004c001cc333c00c0c330300000003000030030f0cc
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3f2fcfcb00f30cfc8c3f2f0fc803f2000cb0032c0fcb33f2
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 1157113247
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf300c83f20f3800100f40cc0000c00333303d
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1160313247
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f4fcc0000c003330001
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cecff40320fc80f3
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1163513247
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc0ce0fc800e0f3803dc0f4ccc0000c000004032
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1173113247
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4ccc3f300013c00cc00000c000c00fc0
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce03cccf300c8332ccf70fdcff43f2
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1176313247
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30f3000c803f200f380f01000f430cc00000300000004c03d
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 1179513247
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4fcc000403d3300fc00000c003c00ccc
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce03cccf300c8332ccf70fdcff43f2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 1189113247
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cc0320fc83fe000403d0000c00333303d
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1205113247
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f4000103c04003d0c33033cc00000300003f003fcc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc00f30c3cc33f303fc803fe33ff4003200fc80ffe
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1208313247
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f43c100f4fcc0000c003330001
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cc0fecff40320fc83fe
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1211513247
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf30fcb3fd00c83fec0f400100f4ccc0000c003f330fd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1214713247
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe00c83f203cf0fd00f703d3f300003000ccc00073fd
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1157113267
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2c00403dc0f4cccf3300cc0000c00c330001
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff380f3c3cc3cecf3800e3fcbff2c038fce
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1160313267
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb3fd00cb0fdc0f40fd0ff7001ff30001f3300003000ccc3f3003d
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fcffcecf38fcec338ff2ffcb00e0f380f3
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1163513267
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c0f40320fc8001c004ccc0000c00f33003d
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff380f3c3cc3cecf380ce003b00ec338fce
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 1173113267
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f2c0380010000c00333003d
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1176313267
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cc03ce003cc03f2000c8c03230038003d0c0040f010c33000000c003300000004c03d
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 1182713267
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc333c0c0cc3333c0cc3033cc0cc0303f000cc0333000f00000000c0033000cf0033f00
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc32000c8c03230cf40c3d330f4cf3d000f73ccc0000730cccfc3030cc0f330c03d
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf380cce3333800ce30c38cf0e30338c00e00fc8c3f2033c8c33233cc8c0f2333c8cc0e
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3cc3cc3cf3003cc3f33cfccc30f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1189113267
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc803dc0f4032f3300010000c003333001
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3cff8ffeffcb03e0ffbffe
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 1205113267
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf80f30fc80320ccb03e00f4ccc0004f000000c00330033d
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1208313267
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320fcb03e0004cc10000c00333003d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1211513267
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8cf2c0f700100f4032ff33ccc3f33c0c0000c003330001
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccffefffb0f30ffb03ec3f8ff20fcb3f2ffcb3fe
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1214713267
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fec3f83fe03cc3f200f40323f300003000ccc000703e
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 2433913287
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f40032f0007000130004003dfc33330cc3c33030000000300000c3300001
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00f303cc00f3c03cfc0f33cfc833f2ccfc8c3f200fcb03f2f0fcbf3f2
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 3713913287
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc803f2c0004003dc00f4f0ccfc33030cc000003000cc3300001
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fc03ccc0f3f03ccf3f2fcfc833f230fcbc3f2ccfc800f3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 4993913287
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003200fcb003dc0004003d000c8f0ccfc33030cc000003000cc3300001
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fc03ccc0f3f03ccf3f2fcfc833f230fcbc3f2ccfc800f3
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 8833913287
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f203cc0010000c00333003d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 11393913287
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3300ccc0004f000000c00f003f00
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cf00fcc3c3320cf403230c83f2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 21633913287
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ff33f0fc80320cc80f300f4ccc0004f000000c00330033d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 6273913427
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f3f0fcfc0f030fccc3f0303ccc0f0f000000003000fc000f03c
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cbc0f2000c800f2c03cb303d3c0f7003dc0004003d0c0f7f03d
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ccc0f3000cf0033003cf33f23cfcbc3f2c0fc8c3f20cfcbf3f2
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff033c30cfcc33c00cfc033cc00f0003f000ff003cc0cf
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 8833913427
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cf303c3c3cf0f00fc03c000000c000c00cc0
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f30cc83f2033cf3dfcf7c3d00f4c3d0cf4032
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 10113913427
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x4301fcf3c3c3cf0cfcf303f003303c000000c003c00c3c
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f303c83f2033ff3d00c833d30f7c3d3cf4332
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
