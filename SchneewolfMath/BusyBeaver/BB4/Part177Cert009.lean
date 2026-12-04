import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1204M : Machine 4 := unpackMachine4 20523493597
noncomputable def c1204tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaef19d66b2eb780719a4000b59d6690a9bc6759ac000119b4600000566d18000000000600a9380001807a4e000060000280719a4
noncomputable def c1204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb19b52396f48000382000a000123aeb7800048e0152000e2756f4800389dbaef59d66b000000032810001368ca040548000382
noncomputable def c1204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729027140012) c1204tll c1204tlr
noncomputable def c1204trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaef59d5738a9bc6755cebaef19d5738a9bd6755ce5dd6000df18a9b80715ce015238ceed8054ceb3bb64dd6000df1aebb80715ce
noncomputable def c1204trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd73aceb7d7758e33abf01533aceb7d375ceb3adf000038cda5c0004eb36975dd638cef59375ceb3bd65dd73acef593758e33abf
noncomputable def c1204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337226116054) c1204trl c1204trr
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761713806) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56758ceb3acc7198071acdb19b40018000), (unpackWindows 9 3 5 0x5d772a6f75bd775a6eb5bd202a40028000), c1204t⟩
theorem c1204tll_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tll.values = true := by
  decide +kernel
theorem c1204tlr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tlr.values = true := by
  decide +kernel
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729027140012) c1204tll c1204tlr (by decide +kernel) c1204tll_closed c1204tlr_closed
theorem c1204trl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204trl.values = true := by
  decide +kernel
theorem c1204trr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204trr.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337226116054) c1204trl c1204trr (by decide +kernel) c1204trl_closed c1204trr_closed
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761713806) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21803493597
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159b4a072b7cef59e40000000ca04000466d281000a01c66932b780719a400000000600a9380001807a4e0000600002cef59e4
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32b7800048e01520000e096f48000382000a000123805cd677aad5bd2000e27405cc677aad5bf319deab56fcd677aad
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682810525) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f95c6777d601733bd57396fccef55ce2e5719ddf5805c80715ce000b7acf2d8b9580037c67e56000df196fc80715ce
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f95deb3bbf2e5638ceefdf958e33bbf2e577aceefc0000e336977e5759ddf5b2b78e33cdecadf7acf3780005eb3697
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796136011734) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685980854) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacef19de77adeb31c6601c40018000), (unpackWindows 9 3 5 0x2df9017395bdf95972b5bd202a40028000), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682810525) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796136011734) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685980854) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 23083493597
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf03203fc8303e0fff000f1000c3f0300cff0f0fd
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 43501217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffbcfe3ffbc3ef0c8c3e33f8ffdf3f43fd0fc4030f0c00f133f7ffd
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 43509217
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefffbcfef0f8cfe0ffbcfdf0c80f100c3c3033f4c3e
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1323517237
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c70cc03c400c00c3c300330cfd
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1323517277
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef0c803e0f3fcfdc3c4cfdc330030f0c00cc03c4c32
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1323517297
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf003fc3230f83cf33f40f1c3c40cc00c3c30c333cfd
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1323517357
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f10cc4c31f0c4f31c333c0c033000c00c3c30c030031
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cff3cbc3233cbcfdf0f4cfd30c8c3e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1323517437
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1323517457
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c40fc00c3c3000f30fc
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1323517477
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fc3230fb3cf33f40f1c3c40fc00c3c30c3f3cfd
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 1323517497
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40fc00c3030f0c30fc
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3ef3f7c3230f8c0f
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 1323517557
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4ff1ffc70fc00c3c3003f00f1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccfef0c8c3ef0fbcfe
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 1323517577
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc80f133f7cfdc3f0cfc00c3c3003f3cfc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cffefff83cf33fbcfeffc8c3ef0f83fe
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 2795517217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f7c32c3c40fd00c3c3003c70fd
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cfc3c3f83c3cf0ffc3
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 2859517217
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230fbcfdc3f4cfd30cb0f100f403100c3c3003c40fd
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ffc3003f3c3c30c3c33f0c0cf
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 3179517217
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc703f130fc700f1000c3f030003c403f1
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f8303e3c0f8f032f03f4f0fdfc3f7f032
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1221tll c1221tlr
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3fff0fcfc3cff0f0cf3fcf0fc3c3ccf0ffcf0c33c3ccf0cf3c303c3c3f0f
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 3435517217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80fd00c3c3003c70fd
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333fbcfe0fcfff3
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 3499517217
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230fbcfdc3f4cfd30cb0f1c0f703100c3c3003c40fd
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 3691517217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40fdc3f40f100c3c300fc4cfd
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3cffefff8cfe30fbc3ef3f83f3
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 3755517217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f8303e3c0cbf032fc0fbc0fd3c3f400f1000c3f030303f7f0fd
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3cfcff3f30cf3cfffeffff80ffe3cffbf3fe0fff833f3
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 3883517217
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0fec3fb3cff0c8cfdf3f40f100c3c30c3c4c3e
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 5227517217
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cc3ef3f7c32c3c4030f0c00f133f4003
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 5291517217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c3000c70f1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf000c00f033c3cf
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 5355517217
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03f803233f7cfdf0cb0f103f7c3000c0c3003c70fd
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ffc3003f3c3000c3c33f0c0cf
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 5547517217
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf133f7cfd03c70f100c3030f0c0cf1
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0f8003003f0cf
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 5611517217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 5675517217
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ccef3be864333bcefa1d0c82f3be801720bcefa190c82f3be800333bcefa000382f3ba0000f3bcee8190c8000ba000000000600ab38000180a4320002e8000c82f3be8
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800058e832000232c80558000382832179de7940e85e779e5000179a0e08b4800179e5000179de7940005e7799d0000000ca04055800399d8320005e794002de779e5
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1996303055848) c1232tll c1232tlr
noncomputable def c1232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d0602f3d4301680bcf50c0028073a2f2d20000183c0004ef371764180bcf50d9060000403a418000100c0005e7acba832179eb2c80e85e7acb2000b79eb3480004ef3403
noncomputable def c1232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c84ef365f03a13bcd97e0c802f365f001d79de13e0c8000065f03a00bcd97dd06001784f641979de13c05a000384f74193bcf50c0074ef3d436418005e13dd065e7784f
noncomputable def c1232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719680318787) c1232trl c1232trr
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775241632946) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b80179de60bcc0018000), (unpackWindows 10 3 5 0x5a169003a106400073a0c641802ac0028000), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1996303055848) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232trl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232trl.values = true := by
  decide +kernel
theorem c1232trr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232trr.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719680318787) c1232trl c1232trr (by decide +kernel) c1232trl_closed c1232trr_closed
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775241632946) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 5931517217
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c3030c70f1
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 5995517217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0f100c3c3003c4cfd
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 6187517217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdcfc4ff1ffc40f1c3c40f000c3c30c3c03f1
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c033003ccfe30fbc3ef3f80cf
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 6251517217
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cc3ef3f7c32c3c4030f0c00f133f4033
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 7723517237
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff103fc7ff0c003c43ff10fc33c3f003c3003f0000c3f03030fc0ff0c
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff3fe0cff8f3fe0cf3ff03e3c3fbf032fc3f4f0320c0fbf0fe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 7723517257
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1003c4ff0cffc3300f10fc30cf0cf3c300f0c000c3f030c3c333f0c
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf0c3fb30feccf3ff0320c0fbf0fdf0fc4f0fd3c0c8f03e
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 7723517337
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fcc3c33c0c0c33f0c0033cf0ffc033000c3c30fcc0c0c
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cf3effc8c3e0f3fc32fcc8ffd33f7cfdfff7cf2
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 7723517357
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff03cfc0fcf0ff3c3f3f03c3c00f30ffcc3fc30000c3f030fccc3f0f0
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf13c0f40c31fcf33ffcc003c7ff0cfc333f30cff030030c03c33fccc
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3320fcc8fc323fff4f0320ccc833fd3cff4f0fd3ccf4ff3d3f3f43ffd
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c3ccf0fcf830cf0cf3c303e0f0f8f3f23c3c8fcf23ffc8333e
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 7723517457
noncomputable def c1241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c4ff1ffc40f1fff3c31fcc4cf1
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1241tll c1241tlr
noncomputable def c1241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c1241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe3cfbf3ef3f8ccf
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tll.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tlr.values = true := by
  decide +kernel
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trl.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trr.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 7723517477
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f7ffcfcf3cfc03c433cffc3c3cfcc0030f0c0330f3c0f3c
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3f8f3efcfbffe30f8ff2ffc8cf2f0cbf32f3cbc3e
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 7723517537
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c03f0ffc3f3000c3c300cc00f0
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe3cfbf3e33f8ffe
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 7723517557
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdffff000f1033c7f0fc000c3f03003cf3f3fc
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3f3e0cf3cfff23fff4f0323cfc8303e
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 7723517577
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffc3cf3f3cf3f00f1
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffe03f8cfef3fbffe
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 9131517217
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c0c8303e0330c0f3d000c3f030003c4f0fd
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 9515517217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0ffc000f103cf43cf0000c3f0300c3c033f0
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0cc303f0c0f3203ff4f03200cc8303e
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 9579517217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd3f3f400f1fcfc3fff003cf7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c03030000c0c030330cff320c0f8fc323fff4f0323ccc83c3e
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 9899517217
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f4fcfd000f40c3d03cf7f3f0fffc3fc30000c3f030ffcc000f1
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0c03c3c0f0fc3c3c3e003ccff323c0c8fc320c0f80cf3
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 10219517217
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3c303e033cc03f303cf4f0fd000c3f030003c4f032
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 10283517237
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400f1f03c7c00c000c30030fc0c0f0cc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3fcf3e0cf3f303e0cfcb33f20c0f80f3e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 10283517277
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2fd58073de00000000ca0417e8e7b74c4dfa39edd31bd58073de08a4e00006000de800374c00000000600a938000180724e000060137e800374c
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6f5c000123bae480003824c520000e08002800048e05fa39ee6b537e8e7b9adeb92000e675314800399d037a39ee6b40548000382
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682810781) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c9bcf73ed20001b9d2f7bae48e78bc6eb92000e33800bcf73ed2037a39e16e817e8e785ba726200012380000e786960001b9d2ed937e8e785ba
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x726f3dce9ddc988073c27001b3dce9dc00bcf73a77000a01cf09dbd70073c27001a01cfb89c9b8073ee2bf5c01cd3bafd70073c27
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047182973918) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3287529030798) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7b9ee601cc0018000), (unpackWindows 14 3 5 0x137e82fd037ae4dc00bb931bf5cdeb8006a629eb9202a40028000), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682810781) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047182973918) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3287529030798) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 10283517297
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00f0cf3c33f20c0f80f3e003c4f0fd000c3f0303c330f032
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 10283517337
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff30fccc3cf303f0c03030330c3c333f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf03cf833cf0c0f833f20ffc83c3e3ccc8f0323f0c8f3fd3c3f4fcfd3fff4ff32
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 10283517377
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc8f3f23c3c8f032fc0cbf0f23c3f7f0cc003c7f00c000c3f0303c333f0fd
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3fff3e0fcf8ff3e0cf3cf33efccfbf03e0c0f8f03e0ccf80f3e
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 10283517437
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8f0fdfc3f4f0323c3f3f0fc000c3f030fc0f000f1
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cfffcf833cf3cf3c3f3efcfc8303e03cf8ff3e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 10283517457
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f23c3cbf0f23c0c8f0fdfc3f7f032003c7f0fcfc0c7f03c000c3f0303c3f3f03d
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33fff3e3c33c33cf0fcfbf33e03cf8333efcfc8303e3ccf8ff3e
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 10283517477
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcbf0fd3c0cbf032fc3f000f1000c3f0303c3f0f0fd
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3fff3e0cf3cf3cf03cf83f3efcfc8303efc0f8ff3e
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 10283517497
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f23cfcbf0fd3c0cbf032fc3f000f1000c3f0303c3f0f0fd
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fff3efc03c33cf03cf83f3e0c0f8f03efc0f8ff3e
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 10283517537
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff0f3fcfcff00ffc3c3f3f0fc000c3f03003fc033fc
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f23c0cbf0320cfc8f0fdffff000f103fc7f0fd
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f83f3e3fcfbff3e0c0fbf03e0ffc8fff2fffc80f3e
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cfffff833cf3cf3c3ffe0cff8f3fefcff8fffe
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 10283517577
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f20c0f833f23c0cbf0323cfc800f13c3f4f0fc000c3f030fc3f3f0fd
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3cffbf3fe0cf3cf0fefc3f8ff3e03cf83f3effcf833fe
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 10283517597
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c33f20c0f80f3e003c4f0fd000c3f0303c3f0f032
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 11755517217
noncomputable def c1263tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x99fa206e8267d281ba061fa206e8237e881ba08df0cf6d2187d281ba00000000c00b1c0003002150cf6d2237d281ba0
noncomputable def c1263tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2b8e06e57d0083db7556b8cf6e57d01881b95f452c00cf1d8df6e56e8267db95ba0000003140572c00cf1d
noncomputable def c1263tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105188514720) c1263tlll c1263tllr
noncomputable def c1263tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x42b0cf8dba35c000b0e0083d254cab8c00d73e14b0001c0972c00070201895b95f6b8e56e57d02695b95f4014000b0e
noncomputable def c1263tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x23adb9636e8eba208dba6ae88236e42b6e58dba6ad28236e9ab0cf8db90ad28236e8eb4a08db90ae88236e
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 153212937070) c1263tlrl c1263tlrr
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2584143229) c1263tll c1263tlr
noncomputable def c1263trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x269687e0809a0a1f820189687e0ab8e5a1f82ae33d27e080620a1f820103dbadd804206eb7601095baddab8e0a1f82
noncomputable def c1263trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1433d22f00048c200c000f48c170006dd408eb8e56eb960263dbae5ab8e06eb9602681bae5809a56eb96
noncomputable def c1263trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187048586134) c1263trll c1263trlr
noncomputable def c1263trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x42b6e5a23d0ae88288f8eba20a23e6ae88288f42b4a0a23e3ad28288f000a20610eb8cf4a05f0006e5998e6ad28288f
noncomputable def c1263trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x9a5a20af02682882bc0425a20afae396882bc0420a20af9ab6e5a23c00288269b0006e59a6eb8e0a20af
noncomputable def c1263trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 153238464655) c1263trrl c1263trrr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 151870755375) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 166123365230) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x9688286e5a204a095b81b3db3d20cf003000), (unpackWindows 13 2 6 0x9ab8eb42b026ae30188d70105cb14b008005000), c1263t⟩
theorem c1263tlll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlll.values = true := by
  decide +kernel
theorem c1263tllr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tllr.values = true := by
  decide +kernel
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105188514720) c1263tlll c1263tllr (by decide +kernel) c1263tlll_closed c1263tllr_closed
theorem c1263tlrl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlrl.values = true := by
  decide +kernel
theorem c1263tlrr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlrr.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 153212937070) c1263tlrl c1263tlrr (by decide +kernel) c1263tlrl_closed c1263tlrr_closed
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2584143229) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trll.values = true := by
  decide +kernel
theorem c1263trlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trlr.values = true := by
  decide +kernel
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187048586134) c1263trll c1263trlr (by decide +kernel) c1263trll_closed c1263trlr_closed
theorem c1263trrl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trrl.values = true := by
  decide +kernel
theorem c1263trrr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trrr.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 153238464655) c1263trrl c1263trrr (by decide +kernel) c1263trrl_closed c1263trrr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 151870755375) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 166123365230) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 11947517217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfdfffc000f13c3f7ff30000c3f030ff0c3f3f0
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0300c0f0f0cf3c303e3c0c8fc323fcc83c3e
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 12011517217
noncomputable def c1265tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0ff30ffcc0fc30000c0f030fc0c3fc30
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f430fd3c3f40c313ffc3fff0000c400f1
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1265tll c1265tlr
noncomputable def c1265trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc8fc320fcc8f0320fff4fffd0c0c83c32
noncomputable def c1265trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c0f0f0f0f80c0303c0c03cf
noncomputable def c1265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1265trl c1265trr
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1265t⟩
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tll.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlr.values = true := by
  decide +kernel
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265trl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trl.values = true := by
  decide +kernel
theorem c1265trr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trr.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1265trl c1265trr (by decide +kernel) c1265trl_closed c1265trr_closed
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 12075517217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f4fcfd003c43ff0fffc000fd0cfc3fc30ffcc3f030000c030300f0c3f3f0
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf03f0c0c0300f0c0f0f0c0f80f323fcc8f0323fff400323f0c83c3e
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 12587517217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5580003822ae757d5f74ab9be157dd0156000de7400000032810000c48ca04ab98df57dd5cee37c2b0173bbeafac05cef0abeb00000418918000000000600ab380001805cee01beb0173bd5f0ac0
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156fabe13c055c2af84f000a01be0bc0000df06170000f84185c002d5f082f0000f83120cab9d5f0bb22ae6f842ec8055c20c9a6000b0625638055be0c9a62ae637c2ec8000420c483
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f0ad5f51beaf842af80df0855efabc037c20c7c1906240018000), (unpackWindows 4 3 5 0x2ae602ac0028000), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 12651517217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfdfffc000f13c3f7ff30000c3f030ff0c3f3f0
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf030cc0f0f0cf3c303e3c0c8fc323fcc83c3e
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 14123517237
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfff30fbcfdf0c83ffc3c7ccc03c700c00c3c303330cfd
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 14123517277
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffcc3ef0cb03e0fffcfdc3c4cfdf330030f0c0ccc03c4c32
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 14123517337
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff3cfbff230f83fffccbffdf0cbcfd03c4cfd3ff7cf2
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 14123517377
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4ccc00c3c30f033ccc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcf83ff3ffc33ef3c8c3ef0f8f3e
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 14123517437
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 14123517457
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 14123517477
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef0c8c3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 14123517497
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff0c8c3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 14123517537
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f133f3cfc00c3c300fc03fc
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 14123517577
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0cbcfc00c3c3033f00f1
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 14123517597
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0c8c3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 15403517217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3e0ffcfff33f7cfd00c3c3003c7c32
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 16683517217
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfef0f8cfe0fffcfdf0c80f100c3c3033f4c3e
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 18027517217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4cfdf3f40f100c3030f0c0cf1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 18091517217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c30c0c70f1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 18155517217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fb03233f7cfdf0cb0f103f7c3000c0c3003c70fd
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 18411517217
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c8c3d00c3c3003c7c3d
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 18475517217
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff30fbcfdf0c80f100c3c3033f7c3e
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 18667517217
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 18731517217
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 18795517217
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 19051517217
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 19115517217
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f8cfd00c3c3003c7cfd
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 20523517237
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0cffc00f13c3f4f0320033003cc000c3f030000300fcc
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 20523517277
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f7f0fd003c4ffccfff3300f10ff30cfccf3f300fcc000c3f030c3f333fcc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc33ff30ffbc3feccfff30fe00ff8f03efc0c8303e0c3fb03fe
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 20523517297
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a72bade4f0a9c8e3b5c82a7238de4f1e9c8e3793c2a72bade4f00002eb7614000038ed6c1e93800018000000000600a938000180000038dd8500002ebb5b0
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcbd35daeb94054800038201531daeb972f4c76bae501535daeb94000576b2810152000e27400000032812a72baed721e9caebb5c800011daca072f4800389d
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103609374152) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a735dadf59e9cd76b7d67a72000df18a9cc76b7d67a731dadf58002aebb4ae4e5ebaed2b80028e3b4ae000a0001239397800048e4e5e38ed2b8a9c80037c6
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66d75ddf4e65b5d777d397ed75ba7001801c777d3990071ddf000a01c6e9d3978071ba7cbd201c73b8054ed75ceecbd3b5d73b8002ed75ba7
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683262190) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501606306690) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5d7638ef6ba8071aed71dac0018000), (unpackWindows 7 3 5 0xf4e4a9ca72fcbd202a40028000), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103609374152) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683262190) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501606306690) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 20523517337
noncomputable def c1295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0fc3ff00033f3000c3c300cc3cf0
noncomputable def c1295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc0c30f0cfc303cc
noncomputable def c1295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1295tll c1295tlr
noncomputable def c1295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f3f4ffdfff7f32
noncomputable def c1295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffefcf8cfef3fbffe
noncomputable def c1295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1295trl c1295trr
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1295t⟩
theorem c1295tll_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tll.values = true := by
  decide +kernel
theorem c1295tlr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tlr.values = true := by
  decide +kernel
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1295tll c1295tlr (by decide +kernel) c1295tll_closed c1295tlr_closed
theorem c1295trl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295trl.values = true := by
  decide +kernel
theorem c1295trr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295trr.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1295trl c1295trr (by decide +kernel) c1295trl_closed c1295trr_closed
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
