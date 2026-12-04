import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c960M : Machine 4 := unpackMachine4 563621397
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f803030300b30023c00830c2003c7303100cc4c031000c000ccf00c4c03d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 563629397
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00c0f30020300830c200cc400f1000c000cc300c4c03d
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 563653397
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d303f400f100cc40f3103fc43ff00033033f0000c030f003fc00fcc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f030c0f833fe0fff830c20cf08cffd30ff40ffd030083fc2
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 563669397
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030300830c20c0f800f1000c000cc00cc4c03d
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 563677397
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd333f4c33d00fc4c03d33cf4033103cc400cc000c00cf000f3000f1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc30cf0c0f030f3f803030c30c033e03cf833c20c3083cc20c0f830fe
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 564981397
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303033340c320c0f800f1000c0333000330030d
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 565141397
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f80303030cb3032fc0c8f0f2003c7f0310ccc7c031000c000cc3c0c7f00d
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 565149397
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f80303030c8f032fc0c8f0f2fc0343331003c73031000c000ccfc0c7c032
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 565157397
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00300c0cf0f2fc0c80c320c0f800f1fc037f031000c000cc0ccc4f032
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 565181397
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x343331003c4f031000c000cc000c7f031
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf0f20c0fbf0323c037f00d0c0c80c32
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 565221397
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00c0ff032030c8f0f20ccc400f1000c000ccfc0c7f03d
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 565229397
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00c0ff032030c8f0f20ccc400f1000c000ccfc0c7f03d
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 565261397
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff43f31003c40fcc000c000cc0ccc40ff1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f030c0f833fe0fff8f0f23cfcbfffd0fff4fffd030c8fff2
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1845285397
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3300cc33303f000c00f0c3c33f0
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbff100c83f13f33fcc03c4ff1
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c973tll c973tlr
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fffef3f8ffe0c0ff3ef0f8f3effc8f32fccbcf230f8cfe
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 3125285397
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c833320fcc8c3f1303c403f1030c8f3cc00f30c3cc303300030003c000cc3c33000f1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c3f030cc3c3303fc3f8030303c0c30fecf0fbfc3e030f8303ecc0fbf03e0f0fb30fe
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 4405285397
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc8c0f23c3c8333200fc40c320fcc8f3cc00f30c3cc303300030003c000cc3c33000f1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c3f030cc3c3303fc3f8030303c0c30fecf0fbfc3e030f8303ecc0fbf03e0f0fb30fe
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 5685285397
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c8332f3300f100c00cc3330032
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c0c3c30c30f3cfbf3ef3c8c3ef0f8303
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 8245285397
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c3203c4032f0c80cc3330c0c00c000cf033ccc
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c0030c0cf3e30fbc3efcf800f
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 10805285397
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c323f33ccc0f300cc00c00f03333fcc
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 12085285397
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f32f3300f100c00cc3330032
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f000c303f0f8f3efcf800f
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 15925285397
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf100c8c32f3300f100c00cc3330cf1
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3030cfcf3ff0f8f3efccbcf230fbf3e
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 17205285397
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f32f3300f100c00cc3330032
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfcf3ef3c8c3ef0fbf3e
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 18485285397
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbf32f3cbc320fc403230c8f32
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c982tll c982tlr
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfc3330fcc3ff0fffef3f8ffefcfbc3e0cf8f3e33f8303
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 21045285397
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f3200c80f10fc4c323f33ccc0f300cc00c00f03333fcc
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0cffefff833f33f8f3efcf8c3ef3cbff2f0fbcfe
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 23605285397
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c323f33ccc0f300cc00c03f03333fcc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffffbcfe3ff830303f8f3efcf8c3ef3cbff2f0f8cfe
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 24885285397
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbfcc03c7ccc00c00cc3330fcc
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf32f0c83323cc8cf2
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030fcfef0f8f3efcfbffe
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 755541397
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103330cc00c0cf0f3c0031
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330f8333ccccfcdc3343cdcf34c02
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 755701397
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d03330cc00c0cf0f3c0031
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc3e0ccf333000b0020f373cd3f34c02
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 755861397
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f1f3c00cc00c0c3033c30cc
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf3333f34c02c3343cdcf34c3e
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 756981397
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f1f3c00cc00c3c3033c30cc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc3e0ccf333cf34fcdc334ccd0f34c32
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 757141397
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cccc3203343cdf0cbc3103c40cc00c0cf000c400d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 757301397
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f83330f34c32f0c80f100340cc00c0cf000c40cd
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 757461397
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d03c70f1c0340ccc330cf000c3c30f3c0031
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f0cc333cccffcd30cb3cdf3343cd3f34c3e
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 4595237397
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103303cc03c43f000c00f033c0ff0
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff8333033ccfe00f8c3e03f83fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 17395237397
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0ccc0f100c0cf003303cd
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 755581397
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c310f333cc00c7ff00333cf000c0cf03fc30cc
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0373f1003700dfcc40f10cc73313cc70f1
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02ff34c02f0083cdcf37f0dcc34f0dc334fcd
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccffe0ccf33330f8f3ef308fc2ff08cfe
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 755741397
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff833330f8fc2c0fb0fe0f3433103c4ff000c0cf00330cc2
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 757181397
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35fc2810000d56245400000032810000ac48a040004b12281394e0000a06e53800028100000000600000000d81400120035f02f5b8000281
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7acb12c5dadeb2c4b176f5b8358955000a06ab174002cb12c5d016f8962556f5be258955000006bf896f5b8000d35016e00354f405b8358955
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103123221) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f5b801aae129ca0000e0af5bcb12ae1016fac4ab86f5beb12ae1adea006b17405b81aaae12debac4b176b7aeb12c5d2dea006b17405bcb12ae1
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x281afbf2000006c120cb7a8358bcaadea0d62f2ab7a8000bea000b8962f28b7ae258bca000a0001a38b7a800dbaa000ad562f2ab7ae258bca
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2985673360258) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783363165) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd0358c4b0d5635894b12035e00340d50000), (unpackWindows 10 3 5 0x2f5b80b7adea5bd6e539ca7adca53940028000), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103123221) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2985673360258) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783363165) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 755589397
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0cccc3e0f3430233f83cc03c4ff000c0cf003303f1
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 3315293397
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ff4c3e0cccccc00c0cf003300f1
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 16115293397
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3fd30fbc3e33300f100c0cf00330cf1
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 755621397
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c70f103330cc00c0cf0f3c3031
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc3e0ccf333fff4c020ff73fd3ff7c02
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 755781397
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d03330cc00c0cf0f3c3c31
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc3e0ccf333000b002cff4ffdfff7c02
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 755941397
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4c3d03c70f1f0f40ccc330cf000c0c30f3c3c31
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33c0cc333cccfffdf00b3fdf3f43fd3ff4c3e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 756421397
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833333f43fdf0080f130f40cc00c0cf0f0c7c3d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 757061397
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0ccc3fd33f7cfdf0cbc3103c4cf000c3c300333c3d
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 757221397
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0ccccfd0ff7c32f0c40f100c0cf00333c3d
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 757381397
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0ccccfd0ff7c32f0c40f100c0cf00333c3d
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 757541397
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc333f0cbcfd0ff4c3ef0f7c3103c4cf000c3c300330cfd
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 758021397
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8333f3f43fdf0c80f1f0f40cc00c0cf0f0c4cfd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 4595317397
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f8c3e0ccc0f100c0cf003303fd
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 9715317397
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3df0300cc00c3c3033c00f1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf3303fc0f30cfc33f3f43fd30f8333
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 3315357397
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3330fcccfe0ff4c3e3ff80f10f30fcc033003033c0ff033303f1
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 16115357397
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c40cc00c0cf03fc0ccc
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3330fcfcfe0ff4c3ef0fbffe
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 2099205397
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10f30fcc03c40cc00c00f00fc0ccc
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe3fc4c3ef0fbcfe
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 3379205397
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30fbc3e0ccc0f100c00cc3330cf1
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 4659685397
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40c203c4cf10fc4ccc0f303f000c00f00330fcc
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3c3fe3ffbffe03f8cfe00f8c3ef0fbcfe
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 4659845397
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02030bcf1c3c4cf1000bccc30c70cc00c00cc33300f1
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ffccc00fcc3c333cccc03330fbc3ec0ccf33
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 4660165397
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf80f133c40cc00c033033300c2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 4660485397
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf8c3ef0fbf3e0c08cf10008ccc00c00cc03c40c2
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 4661445397
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203cbcf1c3c4cf1c0cbcccf0c70cc00c00cc33300f1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ffcccc0fcc3c333ccccc3330fbc3ef0ccf33
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 4661765397
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133303cc00c03f00330fcc
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe0fc8c3ef0fbcfe
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 4661925397
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c00cc3330fcc
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe0fc8c3ef0fbcfe
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 4662085397
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff8333f0f83f230fbcfe3fc40f133c4ccc00c00cc3f300f2
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 5939213397
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc30f30fbc3e0ccc0f133c40cc00c30303330c0d
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 5939269397
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd30343f13fc4f0d03c43cc3f300cc00c00f03330cf1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30c3c3333ffbffe03cff3e33f833e30fbc3e3cfbcfe
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 5939333397
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30c3cc3ef0f833303c4cf100c00cc3330c3d
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 5939341397
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd0fc4ff130f4fcc03c4ccc00c00cc0f30cf1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30c3fffe0ccc0f333fbcfe3ff4c3ef0f8ffe
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 5939349397
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4cfd33c43f13fc43cc3f300cc00c03f033300f1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc30ffff833303cfcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 8499205397
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fc3e3cfbf3e03c4cf100c00cc3330c3e
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 9779365397
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ccc3f30031c3c33f000c3030ccc00cc
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8333f0f8f3e3008f0230fbf3e
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 9779685397
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f020ffc433020c3c40c31003c433f10cf3000cc0c330c3f0000c0c0f033fc03fcc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f3fff8f3fec3ff803333c3f8f03ec03fb003e30f08cfc20c0fb03fe
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 9780165397
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4c0230c4f3103c40cc3330c0c00c000c3c30031
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3ff3e00cc33330fbc3e3c0bf02f308f3e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 9780485397
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c0203c4cf10fc43cc3f300cc00c00f03330031
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fcfe3ffbffe3cfbf3e00f8c3ef0f8cfe
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 9780645397
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ccc00f3cf8c3ef0fbf3e30080f133c4ccc00c00cc00c4f02
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 9781765397
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf8c3ef0fbf3e30c80f133c4ccc00c00cc00c4f32
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 9782085397
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c3203c4cf10fc43cc3f300cc00c03f03330031
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fcfe3ffbffefcf80fe30fbc3e3cf8cfe
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 9782245397
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f133c4ff13f3003100c00cc3330331
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3fffe0ccc30f3cfbf3e3fc8c3ef0fbcfe
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 11059365397
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf80f133c40cc00c03303330002
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 11059685397
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080c23fc4cf10fc40023f30ccc0f303f000c00f003300f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3ffbcfe0ffbffe03f8f3efcfbc3e00f8c3e0cf8cfe
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 11059845397
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c303e3c0f80333003c430f1000c000cc0c3300c02
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 11060165397
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf8cf10008ccc00c00cc03c4c3e
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 11060485397
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf8cf10008ccc00c00cc03c4c3e
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 11060645397
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02000bc020fc40f133c4ff130c43cc3f300cc00c00f03330f31
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f00ccffefff833333f8f3efcf8c3eff0803ef0fbcfe
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 11061285397
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8c32f0c8ff133c43f100cbfcc0f30fcc333003003c00ccf3300f1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8333fcfbc3e3cf803ef3cbff230f8cfe
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 11061445397
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f8f3f1030c803f10c3c4f0f10cfc4f3cc00f3033cc0c3300030003c000cc3c33000f1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c330f03c3c3f330cccc0f3300c3ff0fe0c3f8f0fe3f0fbf03e030f83c3eff0f80333
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 11061765397
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133303cc00c00f00330fcc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 11061925397
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf8cf100c8ccc00c00cc03c4c3e
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 11062085397
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233c4ff100c8fcc00c00cc33300f1
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffe0ccff3e30fbc3e3cfbcfe
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 12339845397
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0023c30830f1fccc400f13c00b3031fc0c430cc000c000cccc3303331
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc30fff0cc0333f003ff033030cfc0330c0f8f03e3c0ccfc33
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 12340485397
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f133c4c3100c00cc3330f31
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0330cccf3ef308c3ef0fbf3e
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 12341445397
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0323c3c800f10c3c4f0320c0c7f031000c000cc0c3303331
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c300f3c03ff00f030cc03333c0f80033fc0cc000f
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 12342085397
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbf3203c4cf13fc4fcc30c4ccc00c00cc0f30f31
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f3ffbffe00cff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 14899213397
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3cd30fbc3e33300f100c0cf00330cf1
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 14899229397
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc43cc3f300f13fc00cc00c0cf00fc0ccc
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3fe3ffbffe03f8cfe0f34c3ef0fbcfe
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 14899237397
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f0cffc3e0f34c3e0ccccf133300f1303003030c0cf003300cd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 14899253397
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13330fcc03c4ff000c033033c00cc
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fbffe0cccf3e0f34c3ef0fbf3e
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 14899277397
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffffe0ccfc3e0f34c3ef3f8cf13f300f1033003033c0ff03330ff1
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 14899293397
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3fd30fbc3e33300f100c0cf00330cf1
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 14899309397
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10f30fcc03c40cc00c0cf03fc0ccc
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfe0ff4c3ef0fbcfe
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 14899317397
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3300f133c7c0c0330cf000c3c30f3c0ccc
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0cfcf3ffcfc33330fcc3e3ff7ffdf0fbc3f
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 14899333397
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c43cc3f300f13fc00cc00c0cf00fc0ccc
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff8333f0f8cfe3fc43fd30fbcfe
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 14899341397
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4fcc03c4cf10330ccc00c0cf03fc03cc
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfe0ff4c3ef0fbcfe
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 14899357397
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c4ff10330ccc00c0cf03fc0fcc
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ccc3f30cffcfe3ff4c3ef0fbffe
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 16179205397
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30fbc3e0ccc0f100c00cc3330cf1
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 17459845397
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02330bcf1c3c4cf1300bccc30c70cc00c00cc33300f1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fc0fc33fccff3333ccf03330fbc3e0ccff33
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 17460485397
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133080f133c43f133303cc00c00f00330fcc
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cffcfe3ffbffe3cfbf3e30fbc3e0cf8cfe
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 17461445397
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c4cf1f0cbccc00c00cc3333c31
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc33330fbc3ef0cfc3f
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 17462085397
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133303cc00c03f00330fcc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff833333fbcfe3fc8c3ef0f83fe
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 18739213397
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4ccc00c30300333ccc
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf330fbc3e0ccfcf3
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 18739269397
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30cfcc3ef0f833303c4cf100c00cc3333c0d
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 18739333397
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30cfcc3ef0f833303c4cf100c00cc3333c3d
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 18739341397
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0fc4ff1f0f4fcc03c4ccc00c00cc0f30cf1
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc33ffff833333cccfef3f8c3e3ff7ffdf0f8ffe
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 18739349397
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf13fc7c3d0f30fcc00c00cc33300f1
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33333ccff3f3f8ffe30fbc3e33fbffe
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 21299205397
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133303cc00c00f00330fcc
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 22579205397
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cffc3e3cfbf3e03c4cf100c00cc3330c3e
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23859365397
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330ccc03030ccc303f0cfc333000c3030c3c000c
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13cc7f3103c7fcc30c73ccf3303cc3f33c31
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80fe30fbc3e3cf80c2f30bc023fc7ff1fc0bfc2
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ccff330cfcc33f0cfffef3f8ffe00cc333
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 23859685397
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff103080f133c43f133303cc00c00f00330fcc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cffcfe3ffbffe3cfbf3e30fbc3e0cf8cfe
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23859845397
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfff3ef0f8f3e0ccccf10308ccc00c00cc03c4c3e
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 23860165397
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcf3e30fbc3efcf80f133c40cc00c033033300c2
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 23860485397
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f3cf8c3ef0fbf3e0c08cf10008ccc00c00cc03c40c2
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 23860645397
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33ff0f8f3efcf8cf10308ccc00c00cc03c4c3e
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 23860965397
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f3cf8c3ef0fbf3e33c4ccc03c4f0c00c0c0c03300f2
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 23861285397
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33ff0f8f3efcf8cf103c8ccc00c00cc03c4c3e
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 23861445397
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8c3e33c43f13fc43cc3f300cc00c03f033300f1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cffffe0cccc3f33fbcfe3cfbf3e03f8ffe
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 23861765397
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133303cc00c03f00330fcc
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 23861925397
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cf10fc4ff10f30fcc00c00cc33300f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 23862085397
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cf13fc4fcc00c00cc33300f1
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffffe0ccff3e30fbc3e3cfbcfe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 25139213397
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4ccc3f300f1c3c33f000c3030ccc00cc
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc0f33cfbf3e3c34c3ef0fbcfe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
