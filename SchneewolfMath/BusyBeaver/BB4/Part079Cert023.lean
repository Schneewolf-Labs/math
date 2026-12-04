import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1531M : Machine 4 := unpackMachine4 14120783287
noncomputable def c1531tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8cd4a0400000022810000dbd4a04077e5b78549c2604660d0077ddb785401de0466152709e5b78349c2776de0d1f09e5b78349c260001080000000010001de0001021f0980004207c2776de0d1f098119834
noncomputable def c1531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2709ddb75c101df76dd705f09ddb75c19c360465ab407d81196ad7c360465ab40038008cbd7c3796ddab670dddb76ad01f796ddab407dddb76ad000196dea740000119a9d7c3776ddab670de5b76ad
noncomputable def c1531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98269853) c1531tll c1531tlr
noncomputable def c1531trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5ea538284e08cb6fb40000045382000e8cb6fb4ef836edbed84e0dbb6fb4ef8232dbed84e0002333670981195c13be0002333407781195c17c2796dd706709e5b75c17c260465704003b6edbed
noncomputable def c1531trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x213800089e784e08cb677cef800089e784e0dbb677c003a3357973be0dbb677cef8232d9df000e0009e5cef8232bdce84e08caf738ef836ebdce000edbaf6f8003a32bdbe84e0dbaf738003b6f5797
noncomputable def c1531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107631490) c1531trl c1531trr
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32184694209) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x8ce5b7bb6e8cd5b7aa32d6dda00200010000), (unpackWindows 7 3 5 0x1384df09c2703be003bc0038000), c1531t⟩
theorem c1531tll_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tll.values = true := by
  decide +kernel
theorem c1531tlr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tlr.values = true := by
  decide +kernel
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98269853) c1531tll c1531tlr (by decide +kernel) c1531tll_closed c1531tlr_closed
theorem c1531trl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trl.values = true := by
  decide +kernel
theorem c1531trr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trr.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107631490) c1531trl c1531trr (by decide +kernel) c1531trl_closed c1531trr_closed
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32184694209) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 14133583287
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b7f475cd232af5bf42001e3d6fd0a016d811d734dbaa000108232a80004200000000040007880004080001d6fec736eaf5bf420
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16dfd1d6b9000004772740007d1dc9d05b60475ae400037ea28101e20476590078fd1d96400000008a0400023b9281
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123467096) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dc94e08f1937e8ed500000114e080007d45382b6dc0023b54f190008ed5000edfa3b14078811d6c901e3f475b26db737e8ed5
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb23addff3c640022bdedb737e8af73c64dfa2bdc003a3b9897002c8eb7fb80038002897000edfaa25edb70008af7
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976936902) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939560645) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3adffd1d023a8ee51d6b7ea6fd000200010000), (unpackWindows 7 3 5 0xb6c00b1e3201e36db80038000), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123467096) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976936902) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939560645) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 14136783287
noncomputable def c1533tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77e57b85401dfb5ee151f0bed7b62c7c2f95ed8b2ecbed7b62c01de0466152ecb811962c7c2e04658b2ec980004200000000040007780004087c260001082ecbe57b62c
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38008cbd01de0465706ecbed7b5b1bb2f95ed6c5f0be57b5b17c2fb5ed6c40006d7ba9dbb2e04656c40000119a9d00008cd4a040002f75281000195eea75f0b81195b1
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1533tll c1533tlr
noncomputable def c1533trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef8232bdde65d8bdaf779976232bdde000e8caf6f8003af6bdbe85d88caf778000004538200019a94e0a1760008ccd01dfb5ed7059760008ccd3be000233340006ea5382
noncomputable def c1533trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21762f6bbef3be0bdaefbcef8232bbef65d88caefbe176232bbef65d8bdaefbd97600089e785d8002279c003a3357973be0bdaf7780038002797000ebdd5e5cef800089e7
noncomputable def c1533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299467840990) c1533trl c1533trr
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32184448449) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36bde57b0232bdd519aaf6b465600200010000), (unpackWindows 8 3 5 0x7c2f765cef800ef85d8cbb00038000), c1533t⟩
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tll.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlr.values = true := by
  decide +kernel
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533trl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trl.values = true := by
  decide +kernel
theorem c1533trr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trr.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299467840990) c1533trl c1533trr (by decide +kernel) c1533trl_closed c1533trr_closed
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32184448449) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 14082383327
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf303fc00003c00fc0000c
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f230fcf3f3cf40fd00c43f130f40f2
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 14082383347
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f230f4f3d03f43f2
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 14111183367
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7cccf033f0cff33f00f303c000000c003c03fc0
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f3c3803f3cfc0f20fc8f3d00f4c3d03f4c0e
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 14123983367
noncomputable def c1537tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f3281000159d6674000000228101da045dd332b8811774c00013acca072b8d67574c01db79d5d332b8800042000000000400076800040801db59d5d332b8de7574c
noncomputable def c1537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf95ceb3ae55e573aceb957958008bc5000e0022ed4f958008bc5000f3aceb972bcde759ad01f2045e6b72bcd6759ad0000045e67407cd6759ad01f379d66b72bc81179ad
noncomputable def c1537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99047837) c1537tll c1537tlr
noncomputable def c1537trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7c81175bacaf2045d6e807cde755ba01f359d56eb2bcd6755bacaf379d56e80005e65382000f3abb2d800000453823e568bceb95795a2f3ae500015994e08003a2eecb6
noncomputable def c1537trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e56002237d79580088df5e573ace35cf95a2f38d75e568bce35c003ceb3697000e8bcda5d795a2eecc65e573abb318f95a2eecc6000e0009a5cf95ceb38d7
noncomputable def c1537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071005756614) c1537trl c1537trr
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976173797) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22f79d6b3aa2f39d6600200010000), (unpackWindows 6 3 5 0x32bc80f95e567cac0038000), c1537t⟩
theorem c1537tll_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tll.values = true := by
  decide +kernel
theorem c1537tlr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tlr.values = true := by
  decide +kernel
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99047837) c1537tll c1537tlr (by decide +kernel) c1537tll_closed c1537tlr_closed
theorem c1537trl_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537trl.values = true := by
  decide +kernel
theorem c1537trr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537trr.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071005756614) c1537trl c1537trr (by decide +kernel) c1537trl_closed c1537trr_closed
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976173797) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 14082383387
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f230f4f3d03f43f2
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 14082383427
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc8c3f33ffffdf3f43fd3ff40f2
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 14082383447
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4f0fd03fc4303dfc0f4fffc000c4f0fc00000f0003cff003f1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff003c80ff20c0fc3ffd3fff7f3fd0cff4f3fd03ff7fffd
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 14088783467
noncomputable def c1541tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f100fc4f0f1fc3c433f1000c4f3fc3fff3f00000000f0003c3f3c031
noncomputable def c1541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f7c0fd003f4c0fd0c3f4303d3c0f7fff10ffc4fff1f00f7f03d
noncomputable def c1541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1541tll c1541tlr
noncomputable def c1541trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f2ffff43ffd3fff400f233ff7f3fd03ff433fd30ff7c3fd3cff7cffd
noncomputable def c1541trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc303f3ff3bffcefc0fff3ce03f3833cefc03bf0ce3cf383fce
noncomputable def c1541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1541trl c1541trr
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1541t⟩
theorem c1541tll_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tll.values = true := by
  decide +kernel
theorem c1541tlr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tlr.values = true := by
  decide +kernel
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1541tll c1541tlr (by decide +kernel) c1541tll_closed c1541tlr_closed
theorem c1541trl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541trl.values = true := by
  decide +kernel
theorem c1541trr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541trr.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1541trl c1541trr (by decide +kernel) c1541trl_closed c1541trr_closed
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 14104783467
noncomputable def c1542tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffc3c3f0fcfc3cff0f30000000f0003f000ff00
noncomputable def c1542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf4fc3d3ccf4f03d00fc40ff10c0f43c3d
noncomputable def c1542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1542tll c1542tlr
noncomputable def c1542trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3bf00eff03800f20c3f43cfd00ff40ff2
noncomputable def c1542trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc3c3f0cfffffcefc33bfccefcf38303f
noncomputable def c1542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c1542trl c1542trr
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1542t⟩
theorem c1542tll_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tll.values = true := by
  decide +kernel
theorem c1542tlr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tlr.values = true := by
  decide +kernel
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1542tll c1542tlr (by decide +kernel) c1542tll_closed c1542tlr_closed
theorem c1542trl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trl.values = true := by
  decide +kernel
theorem c1542trr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trr.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c1542trl c1542trr (by decide +kernel) c1542trl_closed c1542trr_closed
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 14111183467
noncomputable def c1543tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303f3c03fc03ff00fc303fc003cc03f00000000f0003f003f300
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f40ff10c0f4f03d3fff000313c3f0fcfc3cff003f1
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c1543tll c1543tlr
noncomputable def c1543trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30effc380ff2fc03bfc0e0f3f403fd3fcf400fd0c3f400f2
noncomputable def c1543trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcfc3f3ccfcff3f0c0fcf03fff33bf3cefff383c3f
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1543t⟩
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tll.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlr.values = true := by
  decide +kernel
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trl.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trr.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 14117583467
noncomputable def c1544tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db55ddf31af8d5757ac8be355d5eb007681177cc8be20001081af881157ac0000000040007680004086be200010822f881157ac
noncomputable def c1544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1af881155bd000e8aaeed4003aeabbb501da04556f4000557799d00008bcca040002ef32810000045e6740038008bb5
noncomputable def c1544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1544tll c1544tlr
noncomputable def c1544trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e09f17a2abac53b5ebaaeb15f17aeabac53b5e0022b15f178008ac501db55d56f5af8d5755bd8be355d56f4ed7a2abac5
noncomputable def c1544trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aef36973b5ebaae3780038002697000e8bcda5ced780088de7c5e0022359f17a2ab8d67c5ebaae358ed7a2ab8de
noncomputable def c1544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98980738) c1544trl c1544trr
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403169555901) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x155dc08bd575022abbcd179aeab455600200010000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c1544t⟩
theorem c1544tll_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tll.values = true := by
  decide +kernel
theorem c1544tlr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tlr.values = true := by
  decide +kernel
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1544tll c1544tlr (by decide +kernel) c1544tll_closed c1544tlr_closed
theorem c1544trl_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544trl.values = true := by
  decide +kernel
theorem c1544trr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544trr.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98980738) c1544trl c1544trr (by decide +kernel) c1544trl_closed c1544trr_closed
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403169555901) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 14120783467
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd3c3f7f0fdfc0f40ff10c0f400fdfc0c4fffc000c4f0fc00000f0003cff003f1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c0fc33fffcff8f0fefc3fbfffe03fcbfffd003c83ffdfcff40ffd3fff7f03e
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 14133583467
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc33ff003c80ff2fc0f803f10c0f4f0fc00000f000000c400fd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 14136783467
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f433fd03fc4303d003f4fffc000c4f0fc00000f0003cff003f1
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3ffffcffbfffe0c0fc0ff2fc0f8fffd03ff43ffd003cbf0fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 14139983467
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcbf03e0c0f400fd003c8fffc000c4f0fc00000f0003cff003f1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcfffeffff8303ffcff80ffefc3f833fe3cff83ffe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 14082383487
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db55d5f31af8d5757ac8be355d5eb007681157cc8be20001081af881157ac0000000040007680004086be200010822f881157ac
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1af881155bd000e8aaead4003aeabab501da04556f4000557599d00008acca040002eb3281000004566740038008ab5
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e09f17a2abac53b5ebaaeb15f17aeabac53b5e0022b15f178008ac501db55d56f5af8d5755bd8be355d56f4ed7a2abac5
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f17aeab8d73b5e8aae35df17a2ab8d73b5ebaae35ced780088d7000e0009a5c003a2b3697000ebacda5df1780088d7
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90592130) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403169555901) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5575022abacd159aeab455600200010000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90592130) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403169555901) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 14082383527
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8c3f3cfcf3d03f43f100c433130f40f2
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 14082383547
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310fc7cfc0003c00f0f3ffc
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f233f43fd3ff43f2
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 14111183567
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7cfcf0f3f3cfff3cc03f03f000003c003303fc0
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33f3f38c3f3cfc0f20fc8f3d30f433d03f4cce
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 14082383587
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc80fd03c8c3f0fc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 14101591207
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cf40f2033bcc000c43000003c00fc00c3d
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 14104791207
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cf40f203380310cc7f000003c00f300c3d
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 14299991207
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d00c8c3df0f4f3df3000310003c00fc03031
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2ccc8f3230cbc320ccbf32
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bf0e033b0ce0c3b30ec038c0ef038f0e
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ffc0ccc3300fc033c0fcc3
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 14363991207
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333df0f433dc0f703100f4c3df303f003303c000000c003c00031
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c800ec3cbf3203c8cf2cccbc320ccb032fcf403230c8f32
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303300fc03000cccef33b0030338f0efc3830e303bc0ecc3b0ce
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfcc3ff0ff33f00fccc3f30c0c33c0ff03c30f03f
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 14555991207
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f033833203c8cc30cf403130f7f000003c00f300f3d
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 14683991207
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc0ce0cc80f2330c33d00c4c3d3300000f003f00f300f3d
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 14939991207
noncomputable def c1560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f7cc00003c00fc00031
noncomputable def c1560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bcf2003bf3200cbc320cc80f2
noncomputable def c1560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1560tll c1560tlr
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcf3fccccf330ffc33f338c33033830e3c3bf0e3338f33
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560tll_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tll.values = true := by
  decide +kernel
theorem c1560tlr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tlr.values = true := by
  decide +kernel
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1560tll c1560tlr (by decide +kernel) c1560tll_closed c1560tlr_closed
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 15003991207
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e0038c0e0ccbf3d00c80f2f0f403130f7f000003c00f300f3d
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3ff3cff3333ccc3ff0cfcce30cc0ce3c3bf0e3338f33
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 14175191207
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0338f3d03c83030cc7cc000c7f000003c000300c3d
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14303191207
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0ce0c0cc3d0003c0000c40f2
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 14367191207
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f0338303030c03d30f7c000000c0000c40f2
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 14495191207
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c80ce0c0c03130f7f000003c00f300f3d
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 14559191207
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c80ce0c0c03130f7f000003c00f300f3d
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 14623191207
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c3d3cf7cc00003c00fc00031
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcc0300380ce000c303
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 14687191207
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc00303c80ce0c0c03130f7f000003c00f300f3d
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 14815191207
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0338f3d03c833330f7cc000c7f000003c00330033d
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 14879191207
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33330fc0f203383ce33c4ff10003c0000c4c3d
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 14943191207
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3303cc00003c00fc00031
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff33833333c80ce3338c3f
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 15007191207
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3303cc00003c00fc00031
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccccf30338ccef338c3f
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 15135191207
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0338f3d03c83330cc7cc000c7f000003c000300c3d
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 15263191207
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c80ce0ccc03130f7f000003c00f300f3d
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 15327191207
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0ccc0f203380f330f7fc000c7f000003c00f300f3d
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 15211991207
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233f7cfdf0c8c3d0003c0000c7c3d
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3ffbffef0cfcfef0f80fe33f83fe
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 14133591207
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8c3d3cf40fe00c43c0ff03f000003c00f300331
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 14136791267
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f40ffd00fc4f3f13ffc4ffcc000c4f0cc00000f0003cf30f0f1
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0ffffcffe0fff8303ff03fbc3fe03fcbc03e003f833fe
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 14136791287
noncomputable def c1579tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c9e045651007681159446ade0456511eb781159447ade0001081b2780004200000000040007680004086ade0001081f278000420
noncomputable def c1579tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8ac6ad400022b128100011ac4a040038008ab56c9f58d6511f27d63594401db58d6511ab7d6359447adf58d65100000002281
noncomputable def c1579tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140908116292) c1579tlll c1579tllr
noncomputable def c1579tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b648ac6af4ed5a2b1abd5bd68ac6af64f5a2b1abd3b640022af56f90008abd3b560022af56f58008abd93d60022af64f90008abd
noncomputable def c1579tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56253825be51ac6af64f946b1abd00000114e0a4f5c6b1abd93e48ac6af4ed5c6b1abd5bd71ac6af4ed946b1abd
noncomputable def c1579tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578705296061) c1579tlrl c1579tlrr
noncomputable def c1579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013652149) c1579tll c1579tlr
noncomputable def c1579trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c9f58d62b8076d6358ae6adf58d62b9eb7d6358ae7ade04562b9b2781158ae000158d627807681158ae6ade04562b9f2781158ae
noncomputable def c1579trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c9f58d5729ab7d6355ca7adf58d5729b27d6355ca6c9e0455729f2781155ca01da0455729ab781155ca7ade0455728076d6355ca
noncomputable def c1579trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140997376174) c1579trll c1579trlr
noncomputable def c1579trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd68ac5f5d6f900087d793e40021f5ced5a2b17d75bd60021f5e4f580087d7000e8ac5a5c003c6b16973b560021f5ced900087d7
noncomputable def c1579trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f946b17d793d71ac5f5ced946b17d75be51ac5f5ced5c6b17d73b648ac5f5d6f922b17d793e48ac5f5d6f5c6b17d7
noncomputable def c1579trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539838445527) c1579trrl c1579trrr
noncomputable def c1579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533975) c1579trl c1579trr
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1136798) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d408ac6b1456200200010000), (unpackWindows 13 3 5 0x49f25be476c9f27b64f7aded5bc076c9eb5bd676ac0038000), c1579t⟩
theorem c1579tlll_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tlll.values = true := by
  decide +kernel
theorem c1579tllr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tllr.values = true := by
  decide +kernel
theorem c1579tll_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140908116292) c1579tlll c1579tllr (by decide +kernel) c1579tlll_closed c1579tllr_closed
theorem c1579tlrl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tlrl.values = true := by
  decide +kernel
theorem c1579tlrr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tlrr.values = true := by
  decide +kernel
theorem c1579tlr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578705296061) c1579tlrl c1579tlrr (by decide +kernel) c1579tlrl_closed c1579tlrr_closed
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013652149) c1579tll c1579tlr (by decide +kernel) c1579tll_closed c1579tlr_closed
theorem c1579trll_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trll.values = true := by
  decide +kernel
theorem c1579trlr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trlr.values = true := by
  decide +kernel
theorem c1579trl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140997376174) c1579trll c1579trlr (by decide +kernel) c1579trll_closed c1579trlr_closed
theorem c1579trrl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trrl.values = true := by
  decide +kernel
theorem c1579trrr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trrr.values = true := by
  decide +kernel
theorem c1579trr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539838445527) c1579trrl c1579trrr (by decide +kernel) c1579trrl_closed c1579trrr_closed
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533975) c1579trl c1579trr (by decide +kernel) c1579trl_closed c1579trr_closed
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1136798) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 14136791467
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4fffd0c0f4f0fd3cff4fffc000c4f0fc00000f0003cff003f1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3ffeffff8303ffc3f833fe03fcbf03e003fbf3fe
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 2) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 2) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 2) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 14136791487
noncomputable def c1581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db55d6711b37d5759ac7cdf55d66b007681159c47cde0001081b3781159ac0000000040007680004086cde0001081f3781159ac
noncomputable def c1581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f9a2ababd3b660022af66f98008abd3b668aaeaf4003a2abab500008ac4a040002eb1281000e0022ad4003aeabab5
noncomputable def c1581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1581tll c1581tlr
noncomputable def c1581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cdf55d5739b3781155ce7cde0455738076d5755ce00000456278000557589e9be6baaeaf4000004538200015894e0807681155ce
noncomputable def c1581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f9aeab7d73b668aadf5e6f9a2ab7d73b66baadf5ced980087d7000e0009a5c003a2b1697000ebac5a5e6f980087d7
noncomputable def c1581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145291556302) c1581trl c1581trr
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020506323645) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5575022abac5158aeab455600200010000), (unpackWindows 7 3 5 0x137cced9be6f6cde03b40038000), c1581t⟩
theorem c1581tll_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tll.values = true := by
  decide +kernel
theorem c1581tlr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tlr.values = true := by
  decide +kernel
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1581tll c1581tlr (by decide +kernel) c1581tll_closed c1581tlr_closed
theorem c1581trl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581trl.values = true := by
  decide +kernel
theorem c1581trr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581trr.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145291556302) c1581trl c1581trr (by decide +kernel) c1581trl_closed c1581trr_closed
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020506323645) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 14335191207
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe0f0cc3d0003c0000c40f2
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 14527191207
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03f8f3d03c83c300c7cc0ff003000003c00fc00c3d
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 14591191207
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03f8f3d03c83c30cc7fc000c7f000003c00f300c3d
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 14655191207
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c4c3d3cf7cc00003c00fc03fc0
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fccc30cf80fe030c3c3
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 14719191207
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3f000c0f203f830330f7fc000c7f000003c00f300f3d
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 14911191207
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f330fc0f203f83fe30f4cfd0003c0000c4ffd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 15167191207
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f03c8c3d3cf40fe00c43c0ff03f000003c00f300331
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 15359191207
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe0fccc3d0003c0000c40f2
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 14085599227
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff30f40f20338c0c00c7c0000030000030c31
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 14101599227
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c330c0f300c0c0c033000003000f003f00
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0338c3f3cfcf3d30c4f3130f40f2
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 14104799227
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0ccc03f000003000f0030c0
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0338c3f3cfcf3d0cc4f3130f40f2
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 14117599227
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3d03c80fe30300310003000f000c31
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 14120799227
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3d03c80fe30300310003000f000c31
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 14127199227
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3d03c80fe30300310003000f000c31
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 14133599227
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc03033cc00f033c0cc03f000003000f0030c0
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc0f203f8c3f3cc4c3d00c4c310cc4f3d
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
