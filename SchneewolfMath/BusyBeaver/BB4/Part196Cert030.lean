import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2070M : Machine 4 := unpackMachine4 6152719217
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1dd98e76a7bd70139da972ac04e76a4fd70139da90000ca8ca040770139da9575c04e76a7ae52731cd855940027360ee52731cd83b9400273600000000180000196546000770009ca8eb9400273600000003281
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x72bb1cefae8003c73beba01fb1cefae95dea73beba72ba9cefae8fdea73bebaef7a9cefae8003a73beba00015194e08000273b91e002404e59b55d76639da9ef5d98e76a40038139db900000194e0807ea73beba
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088612965801) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9cb2b2dcab01398b3eb9404e6d1fae50000b27000e000dc5c003b2a371755940002c9c077000050f72ac000120ecab0000483eb949cefb695dec73bebaef7b1cefae8ee5273beda3b94000120c077659550f
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bdee63976f3f7b98e5dbd5dee63976fef7a04e5dbcfde813976f577a04e5dbc07ee63976f01fa04e5dbcfd72731567ef5c9cc559fbd700095673f5c002559d5d7000956772ac002559dcae813976f
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023585471319) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090593734330) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x663902739655398a72c0012ca8c0018000), (unpackWindows 15 3 5 0x1def55de9fbd72ba03f5cab77ae575c7eb80772acaeb9477280038000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088612965801) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023585471319) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090593734330) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 6152759217
noncomputable def c2071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc40fdc3f73fd
noncomputable def c2071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2071tll c2071tlr
noncomputable def c2071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cfceffc83cecf3bfce
noncomputable def c2071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2071trl c2071trr
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2071t⟩
theorem c2071tll_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tll.values = true := by
  decide +kernel
theorem c2071tlr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tlr.values = true := by
  decide +kernel
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2071tll c2071tlr (by decide +kernel) c2071tll_closed c2071tlr_closed
theorem c2071trl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071trl.values = true := by
  decide +kernel
theorem c2071trr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071trr.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2071trl c2071trr (by decide +kernel) c2071trl_closed c2071trr_closed
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 6152775217
noncomputable def c2072tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd70139da9575c04e76a40000003281000196d4a040770139da93b940027363ae50009cd8000000006000770009ca800009cb6b215050009cd8
noncomputable def c2072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f7a9cefae8003a73beba01fa9cefae9caea73beba00000194e0800036a538272a004e76a40038139db9002404e5bb4000273b91e
noncomputable def c2072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2072tll c2072tlr
noncomputable def c2072trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae50000b2754140002c9c077000050f000e000dc5c003e5b57173b94000120dcab0000483ef7a9cefae8ee5273bec2eb949cefb0a0ab0000483
noncomputable def c2072trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e5dbdcae813976f3f7a04e5dbd5de813976fef5c002559dca8000956701dc9cb555cfd70009567575c002559c07e813976f
noncomputable def c2072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023545677879) c2072trl c2072trr
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1502877040314) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ce5b54e5a00240018000), (unpackWindows 15 3 5 0x1def55de9fbd72ba03f5ca877ae575c7eb80772a0aeb9477280038000), c2072t⟩
theorem c2072tll_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tll.values = true := by
  decide +kernel
theorem c2072tlr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tlr.values = true := by
  decide +kernel
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2072tll c2072tlr (by decide +kernel) c2072tll_closed c2072tlr_closed
theorem c2072trl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072trl.values = true := by
  decide +kernel
theorem c2072trr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072trr.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023545677879) c2072trl c2072trr (by decide +kernel) c2072trl_closed c2072trr_closed
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1502877040314) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 6152799217
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd70139da9b75c04e76a400000032810000da8ca040770139da93b940027363ae50009cd80000000060000065b518001dc00272a2d050009cd8
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea73bebab77a9cefae8003a73beba01fa9cefae956ea73beba00000194e08000546538255a004e76a40038139db9002404e5bb4000273b91e
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2073tll c2073tlr
noncomputable def c2073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d050000b2772ac04e60dc0038003717000eda8dc5fae50000b2782ac000120c077000050f72ac9cefb08ee5000048372ac000120c07765b550f
noncomputable def c2073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e5dbd56e813976f3f7a04e5dbedde813976fef5c002559d56800095673b949cb6d5cfd70009567b75c002559c07e813976f
noncomputable def c2073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41081547) c2073trl c2073trr
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156282) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e72daa72d0012da8c0018000), (unpackWindows 16 3 5 0xef7b6ef4fdeaadd01fae55956877aeb75c7eb80775a0aeb9477280038000), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073trl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073trl.values = true := by
  decide +kernel
theorem c2073trr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073trr.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41081547) c2073trl c2073trr (by decide +kernel) c2073trl_closed c2073trr_closed
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156282) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 6155847237
noncomputable def c2074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3300f1c3c400c00c00f0c3c00cc
noncomputable def c2074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2074tll c2074tlr
noncomputable def c2074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2074trl c2074trr
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2074t⟩
theorem c2074tll_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tll.values = true := by
  decide +kernel
theorem c2074tlr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tlr.values = true := by
  decide +kernel
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2074tll c2074tlr (by decide +kernel) c2074tll_closed c2074tlr_closed
theorem c2074trl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trl.values = true := by
  decide +kernel
theorem c2074trr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trr.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2074trl c2074trr (by decide +kernel) c2074trl_closed c2074trr_closed
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 6155847277
noncomputable def c2075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40cc00c00f0c3c30cc
noncomputable def c2075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2075tll c2075tlr
noncomputable def c2075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2075trl c2075trr
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075tll_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tll.values = true := by
  decide +kernel
theorem c2075tlr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tlr.values = true := by
  decide +kernel
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2075tll c2075tlr (by decide +kernel) c2075tll_closed c2075tlr_closed
theorem c2075trl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trl.values = true := by
  decide +kernel
theorem c2075trr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trr.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2075trl c2075trr (by decide +kernel) c2075trl_closed c2075trr_closed
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 6155847297
noncomputable def c2076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40cc00c00f0c3c30cc
noncomputable def c2076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2076tll c2076tlr
noncomputable def c2076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2076trl c2076trr
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tll_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tll.values = true := by
  decide +kernel
theorem c2076tlr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tlr.values = true := by
  decide +kernel
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2076tll c2076tlr (by decide +kernel) c2076tll_closed c2076tlr_closed
theorem c2076trl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076trl.values = true := by
  decide +kernel
theorem c2076trr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076trr.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2076trl c2076trr (by decide +kernel) c2076trl_closed c2076trr_closed
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 6155847337
noncomputable def c2077tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x59d24f863490001c02618d25641d24f863494164095196ca400000000c5010164095196ca5659025465b2959028025465e107520093e13059d48024f84c0a79e0002541c0000000000c01029e0002541c00748000984c1029e00951978
noncomputable def c2077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x59465b750964165196dd4259641465b74a805905196dd2a41641465b74a9640a00025e3e59028000078980000003147020000098635879029e000007025967493e18d25640a25465b7929e7800001c09029e00001e26
noncomputable def c2077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287647464973129) c2077tll c2077tlr
noncomputable def c2077trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1641624f8508e59640024f2a1800160098508e0164000092a1905963e18d67659658f86359d905900093ca8659058f86359d965903e18d67600058f86359d805903e18d67641659465b750965965196dd4241640f86359d805963e18d676
noncomputable def c2077trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x41674951949bd659d2546526f59074951949bd075200950c6759d480254319c059d2546526f0001c0003485c748c00000903007480000303ca787000009034165893e14239659624f8508e79e1c0000240dd48c00024f53
noncomputable def c2077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6142423486606) c2077trl c2077trr
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6143172074818) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x24f8402612546402540093c00090000c0000), (unpackWindows 20 3 6 0x29e79029e59675059d01675641d59659059601659641600059675241d4801d259641059001641640a0001c0000), c2077t⟩
theorem c2077tll_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tll.values = true := by
  decide +kernel
theorem c2077tlr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tlr.values = true := by
  decide +kernel
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287647464973129) c2077tll c2077tlr (by decide +kernel) c2077tll_closed c2077tlr_closed
theorem c2077trl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trl.values = true := by
  decide +kernel
theorem c2077trr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trr.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6142423486606) c2077trl c2077trr (by decide +kernel) c2077trl_closed c2077trr_closed
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6143172074818) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 6155847377
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3200fc833f1000c8033200f300fcc000c0c0f00033000f1
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c33f30ffccc00fc00cc30330033803ce03f3830f3
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 6155847397
noncomputable def c2079tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2948c0093e588a52300009962123220002658875230024f962001d2000265300000000000c0102a00002541c01640951f64a1d48c00026588
noncomputable def c2079tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1651f65b414a94893e59cc5da5224f96731a694893e59cc69a520099673101d4802659cc52a52009967317694802659cc4075224f96731
noncomputable def c2079tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c2079tlll c2079tllr
noncomputable def c2079tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1da522659e932590280000809807522659e9324a9489967a4c80000003147027523002659e26948c0099678940a8000001c0800002659d61e
noncomputable def c2079tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74f967a529da692659e94aa69a49967a52807692659e94a000749967a529d4a92659e94aa52a49967a5292a692659e94a
noncomputable def c2079tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 732627574843698) c2079tlrl c2079tlrr
noncomputable def c2079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30074824521) c2079tll c2079tlr
noncomputable def c2079trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa8070000090300001f65b7568059000024a960005802654279da693e59e94aa52a4f967a52807693e59e94a4a9a4f967a52a9a693e59e94a
noncomputable def c2079trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48c8800093d4d232200002227a5230000988fc00070000d21748c880000240cc8a200000903007480000303e948c00002227
noncomputable def c2079trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128144644245763) c2079trll c2079trlr
noncomputable def c2079trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d4a90099529fa69480009325dda520093cc97a6948024f325d2a5200024c970007547d949bdd48c0095227f5902802547e0dda5200024c97
noncomputable def c2079trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xa69a493e54a7d2a6924f9529f769a493e54a7e9a690099529f01da402654a7d2a690099529f769a402654a7c076924f9529f
noncomputable def c2079trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 726403533853343) c2079trrl c2079trrr
noncomputable def c2079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8049394175079) c2079trl c2079trr
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 515298337352010) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x93e500994951f51f6402540093c00090000c0000), (unpackWindows 21 3 6 0x29a69769a52a6901da694a9752a5232240a80001d0005a9a52769492a5201d4801d201642948c75231640a0001c0000), c2079t⟩
theorem c2079tlll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlll.values = true := by
  decide +kernel
theorem c2079tllr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tllr.values = true := by
  decide +kernel
theorem c2079tll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c2079tlll c2079tllr (by decide +kernel) c2079tlll_closed c2079tllr_closed
theorem c2079tlrl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlrl.values = true := by
  decide +kernel
theorem c2079tlrr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlrr.values = true := by
  decide +kernel
theorem c2079tlr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 732627574843698) c2079tlrl c2079tlrr (by decide +kernel) c2079tlrl_closed c2079tlrr_closed
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30074824521) c2079tll c2079tlr (by decide +kernel) c2079tll_closed c2079tlr_closed
theorem c2079trll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trll.values = true := by
  decide +kernel
theorem c2079trlr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trlr.values = true := by
  decide +kernel
theorem c2079trl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128144644245763) c2079trll c2079trlr (by decide +kernel) c2079trll_closed c2079trlr_closed
theorem c2079trrl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trrl.values = true := by
  decide +kernel
theorem c2079trrr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trrr.values = true := by
  decide +kernel
theorem c2079trr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 726403533853343) c2079trrl c2079trrr (by decide +kernel) c2079trrl_closed c2079trrr_closed
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8049394175079) c2079trl c2079trr (by decide +kernel) c2079trl_closed c2079trr_closed
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 515298337352010) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 6155847477
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f2ffc4032c0cb3f2
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3803330cf3ce033b0ce0f38fce
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 6155847537
noncomputable def c2081tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f303f030fc3c3f0303c3c0f0000c000f0c03c003f0
noncomputable def c2081tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc433f1ccfc4f3f1c0fc4c3f1003c700f100fc7c3f1
noncomputable def c2081tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c2081tlll c2081tllr
noncomputable def c2081tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcbfff1000c803f20ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c2081tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffc8cff2f0fc80ff2c3fcbcff2
noncomputable def c2081tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2081tlrl c2081tlrr
noncomputable def c2081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2081tll c2081tlr
noncomputable def c2081trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f380fcec3f38cfcec0f38c3ce0033b00ce00f3bc3ce
noncomputable def c2081trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c000fc003cc00f000cf0033cff38ffcefff383033
noncomputable def c2081trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2081trll c2081trlr
noncomputable def c2081trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cfcc33c03cf3033fc0cf0c33f03cf
noncomputable def c2081trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c2081trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c2081trrl c2081trrr
noncomputable def c2081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c2081trl c2081trr
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2081t⟩
theorem c2081tlll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlll.values = true := by
  decide +kernel
theorem c2081tllr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tllr.values = true := by
  decide +kernel
theorem c2081tll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c2081tlll c2081tllr (by decide +kernel) c2081tlll_closed c2081tllr_closed
theorem c2081tlrl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlrl.values = true := by
  decide +kernel
theorem c2081tlrr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlrr.values = true := by
  decide +kernel
theorem c2081tlr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2081tlrl c2081tlrr (by decide +kernel) c2081tlrl_closed c2081tlrr_closed
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2081tll c2081tlr (by decide +kernel) c2081tll_closed c2081tlr_closed
theorem c2081trll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trll.values = true := by
  decide +kernel
theorem c2081trlr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trlr.values = true := by
  decide +kernel
theorem c2081trl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2081trll c2081trlr (by decide +kernel) c2081trll_closed c2081trlr_closed
theorem c2081trrl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trrl.values = true := by
  decide +kernel
theorem c2081trrr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trrr.values = true := by
  decide +kernel
theorem c2081trr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c2081trrl c2081trrr (by decide +kernel) c2081trrl_closed c2081trrr_closed
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c2081trl c2081trr (by decide +kernel) c2081trl_closed c2081trr_closed
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 6155847557
noncomputable def c2082tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40fc00c00f0c3c30fc
noncomputable def c2082tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2082tll c2082tlr
noncomputable def c2082trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2082trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2082trl c2082trr
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082tll_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tll.values = true := by
  decide +kernel
theorem c2082tlr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tlr.values = true := by
  decide +kernel
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2082tll c2082tlr (by decide +kernel) c2082tll_closed c2082tlr_closed
theorem c2082trl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trl.values = true := by
  decide +kernel
theorem c2082trr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trr.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2082trl c2082trr (by decide +kernel) c2082trl_closed c2082trr_closed
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 6155847577
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40fc00c00f0c3c30fc
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 6155847597
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x7694802659cc69a520099673100000000314040752009967313294802659cc5d48c00026588a52300009962005902557d9280000000000c0102a00002551c00748000994c0c88e00026588
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x769a49967a52a9a692659e94a48ca49967a52807692659e94a329a49967a52800002659d61e590280000809902a0000007020005957d96d040007009967490000000c51c08001d2659e94a
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320103922624313) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xa52300000889cc88e0000222788e880000240c01d200000c0f0001c0003485ca807000009031d2300000240c059000024a96752309967a62a948c2659e98a0005802654279232200000903
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x769a402654a7e9a690099529f48ca402654a7c07690099529f329a402654a7cca5200024c97769480009325dd48c0095627f01d48955f319c001d55f6526f5902802557e0e9a5200024c97
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320103912722007) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2107039066) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x2652557d57d90095400090000c0000), (unpackWindows 21 3 6 0x29a69769a4ca6901da5232948c8902a0000740016a6949da523294807520074805903223a948c75231640a0001c0000), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320103922624313) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320103912722007) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2107039066) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 6159047217
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83cecfcbff10fc8ff2cfc70f10fc70f000c00f003c4ff1
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0333f3bfce003f0cf
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 6165447217
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc40cf10cfc4cff0000c00f30303c000f1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33f0ff303f3b0033c0fccc00f
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 6168671217
noncomputable def c2087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f310cc7331fcc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2ff340f233cb3cdfc343cdcc34ff1ffc430d3c34fcd
noncomputable def c2087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2087tll c2087tlr
noncomputable def c2087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f3c3cc33300cf033ccccfce0f3b3ce333bff2033b0cef33bfce
noncomputable def c2087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c2087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2087trl c2087trr
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tll_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tll.values = true := by
  decide +kernel
theorem c2087tlr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tlr.values = true := by
  decide +kernel
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2087tll c2087tlr (by decide +kernel) c2087tll_closed c2087tlr_closed
theorem c2087trl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087trl.values = true := by
  decide +kernel
theorem c2087trr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087trr.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2087trl c2087trr (by decide +kernel) c2087trl_closed c2087trr_closed
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 6168695217
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f340cf2033c433f10ffc43ff003cc4c0f0000c00f3033fc000f1
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f33c3c3f0f30fcf0ff303f3b0033c0fcccff3
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 6168719217
noncomputable def c2089tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cc5572fcd8b3140027363ac50009cd83b155cbf360003e775cb000000000600000660918001d800272a0ec50009cd8
noncomputable def c2089tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bd60139da9559804e76a4fd60139da9b75804e76a40006eb981d0000000ca04000412328100019dc8a040760139da9
noncomputable def c2089tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4038702857432) c2089tlll c2089tllr
noncomputable def c2089tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273b91e00000194e0800024653820001b914e0bbd665f9da9559997e76a4fd665f9da9b75997e76a40038139db1
noncomputable def c2089tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ab3f3beb2b77a9cefacbbdea73beb2000efcefac956ea73beb262ac9cefacacab273beb201fa9cefac8fdea73beb2
noncomputable def c2089tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980663986) c2089tlrl c2089tlrr
noncomputable def c2089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31782313385) c2089tll c2089tlr
noncomputable def c2089trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76000050f3b14000120d8ab000048300015cc120eddebf3beb201fafcefac956ebf3beb23f7afcefacbbdebf3beb2
noncomputable def c2089trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76273bacb3b155cc2c9fac56eb9b3f62adbae5f0ecc50000b27000e000d85c003c123617000f9dc985fac50000b27
noncomputable def c2089trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31782376719) c2089trll c2089trlr
noncomputable def c2089trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cab013966fb7595cbd59fbd6572f56762ad9dd559fbd600095675598002559cfd60009567b758002559cfd6572f567
noncomputable def c2089trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bdee5f966f55bb97e59bcfdee5f966fb77b97e59bfbde813966f55ba04e59bcfde813966fb77a04e59bc07ee5f966f
noncomputable def c2089trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33958368879) c2089trrl c2089trrr
noncomputable def c2089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470262131543) c2089trl c2089trr
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069625745074) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x273bdd7397e409ce775cee55cc2b97e6090013048c0018000), (unpackWindows 18 3 5 0x3bdedbbd3f7aab7407ed95662addeb2dd61fac559803b1565758ab31476280038000), c2089t⟩
theorem c2089tlll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlll.values = true := by
  decide +kernel
theorem c2089tllr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tllr.values = true := by
  decide +kernel
theorem c2089tll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4038702857432) c2089tlll c2089tllr (by decide +kernel) c2089tlll_closed c2089tllr_closed
theorem c2089tlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlrl.values = true := by
  decide +kernel
theorem c2089tlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlrr.values = true := by
  decide +kernel
theorem c2089tlr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980663986) c2089tlrl c2089tlrr (by decide +kernel) c2089tlrl_closed c2089tlrr_closed
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31782313385) c2089tll c2089tlr (by decide +kernel) c2089tll_closed c2089tlr_closed
theorem c2089trll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trll.values = true := by
  decide +kernel
theorem c2089trlr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trlr.values = true := by
  decide +kernel
theorem c2089trl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31782376719) c2089trll c2089trlr (by decide +kernel) c2089trll_closed c2089trlr_closed
theorem c2089trrl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trrl.values = true := by
  decide +kernel
theorem c2089trrr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trrr.values = true := by
  decide +kernel
theorem c2089trr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33958368879) c2089trrl c2089trrr (by decide +kernel) c2089trrl_closed c2089trrr_closed
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470262131543) c2089trl c2089trr (by decide +kernel) c2089trl_closed c2089trr_closed
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069625745074) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 6168751217
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f310cc7331fcc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2fff40f233cb3fdfcf43fdccf4ff1ffc433d3cf4ffd
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f3c3cc33300cf033ccccfce0f3b3ce333bff2033b0cef33bfce
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 6168759217
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15460137ca90000000ca040005f30281000199dde768c50009bd0000000006000760009ba8000f7cceec36c50009bd0
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6f69be76c9eaa26f9db255369be76c80006605382ded804df2a40038137cb100000194e0800026f981e
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2866355076265) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d89be670e8c50000a27db14000289c00380036173b14000120d8aa000048301d8000143c003df30617
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef604dd99d54d8137667a6f604dd99c007df3355f5518002557e9b6000955fded8002557deaa0137667
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65807555151) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830480608690) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9be409bdf33be6000240018000), (unpackWindows 14 3 5 0x37bdd37b5536f550007ef6ca6d8aa3007601eadb1546280038000), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2866355076265) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65807555151) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830480608690) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 6168775217
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bae62740760139da90000000ca04000662328100019dc8a04ec50009cd8b31400273600760009ca8000000006000005731180000f9dd72c3ac50009cd8
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1fa9cefac956ea73beb200009cee478003a73beb272ac9cefac8000006538200011194e0bbd60139da93f5804e76a6dd60139da9000e04e76c40006e45382
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470490713513) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeb140002c9cec56eb9747000f988d85c003e772617b3140002c9c076000050f01d95cc543cec50000483b77a9cefacbbdea73beb262ac000120c0038003617
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb77a04e59bfbde813966f01fa04e59bd56e813966f3f7a04e59bfbd60009567629d9dd559cfd6000956753949ceed5d5660009567b758002559dcab013966f
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31716522699) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090560179890) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x139deeb902739dd73b957310013988c0018000), (unpackWindows 18 3 5 0x3bdedbbd3f7aab7407eb956629ddeb2dd61fac559803b14e5758ab31476280038000), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470490713513) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31716522699) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090560179890) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
