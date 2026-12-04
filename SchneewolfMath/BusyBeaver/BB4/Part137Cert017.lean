import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1039M : Machine 4 := unpackMachine4 152531397
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0000c03323c0cbf0320c3c8300d000c80001000c0000c003043032
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 216531397
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0380003fc0c803320c3c800320c0c800c1000c0000c0c034f032
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 280531397
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 408531397
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 472531397
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0000c03323c0cbf0320c3c8300d000c80001000c0000c003043032
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 536531397
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0380003fc0c803320c3c800320c0c800c1000c0000c0c034f032
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 600531397
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 728531397
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e00cccf20334332f03800c030433000c0c303cc0c0d
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 792531397
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300038f00e00cc8f032fc0c830f2000c800c10c0340001000c0000c0c0043032
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 856531397
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e000cff03200cc830f20c0343032000c0000c00304f032
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 920531397
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0ccf00e000cc30330c0340332000c0000c0030430f2
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 1048531397
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33bfcef038cf23fcbf0e3c343c1303400c00c00f00304332
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 1112531397
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf2f038c0d00c000c0304332
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 1176531397
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e00cc0f233c8c0e0034c0d00c000c0304332
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1240531397
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f3f33bc0efc3bfce33c8f0d0cc80c100c000c3034ff2
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 88531497
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x100f0c3cf0f30f000c3030ccc33f0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c37fc13307cc13f0400d
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03300fc033c0fcce0c38f0efc3bfce
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 280531497
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c13037c0d30f3c3c00c003cc0f00c1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300fcf23ccbf3233cbc0e
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 728531497
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3cfcf00c130f3c3c00c3c3000f033c
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cccf23337ccd0ccbc0e
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 920531497
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330cc8cf2f0380c13034c3c00c003cf0f3c0d
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 88531597
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf2f038c0d00c003c0304332
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 152531597
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc8cf2f03800d00c003c0304c0d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 216531597
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03800c30c3cbf03200cc8000e0c0c8300d000c80001000c0003c00304f032
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 408531597
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f03bf0e0304c0d00c033000f0332
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 536531597
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf2f038c0d00c003c0304332
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 600531597
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030fc0efc38003303433200c003c0304cf2
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 792531597
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf2f038c0d00c003c0304332
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 856531597
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccf2303bc0e0034c0d00c003c0304332
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 1048531597
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f33bfcef038cf23fcbf0e3c343c1303403c00c03f00304332
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 1112531597
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff380f3fc38ff2f03bcce0cc8c0d3c340c100c003c0f04cf2
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 1176531597
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380f30fcbc0efc3830d0cc80c100c003c3034cf2
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 1240531597
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f33bc0efc3bfce33c8f0d0cc80c100c003c3034ff2
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 1304555217
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf33cbc0e30340300304332
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 2584555217
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33cbc320ccbc0e00c8c0df03700100c00010304c32
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 3864555217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc323037c0d00c00c1c304032
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303fcf23ccbf3233cbc0e
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 5208555217
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c00c13034cf2
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 5528555217
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c00c13034cf2
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 5848555217
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d3c340cd33c0ff000c0c303cc00c1
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff380330ccff0e33c8ff2f03bcce
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 6168555217
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330ccfccef03bf0eff38cf23c343320f0403003c00c13034ff2
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 7704555217
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf33cbc0e30340300304332
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 8984555217
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c038000ffc0c803320c3c800320c0c800c1000c000010c034f032
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 10264555217
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0003ff03200cc830f2000c83032000c000c10c034f032
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 11928555217
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c00c13034cf2
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 12568555217
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff38033fc38ff2f03bcce0cc8c0d3c340c100c00f00f04cf2
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 14360555217
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fccf2f03830330340cd00c0c300304332
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 14488555217
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c03f33cbc0efc38c0d0334f3000c0c300304332
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 15128555217
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f04c0d3c340f000c0c303cc00c1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffce0ccff0e33c8ff2f03bcce
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 15320555217
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23c340cd0cc80c100c0c303cc0c0d
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fcffcef03bf0ef338333
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 15384555217
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c038003f0c3cbf03200cc8000e0c0c8300d000c83001000c0000100304f032
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 16664555217
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33cbc0e00fcc32f0c8c0d00c00c1f034332
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 18008555217
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040010304cc1ccc30f000c30300cc33f0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc3403230cbc0dff0400d3034f0d
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3bc0e0c38f0ef3c8ff23ccbf3233cbff2
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffc0c03f30ffc03ff38003300cf03
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 20504555217
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3803ffc38ff2f03bcce0cc8c0d3c340c100c00f00f04cf2
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 21784555217
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f33cbc0e30340300304332
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 23448555217
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fccf2303bc0e303433200c00c100340f2
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 24088555217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23034f0d0cc83c100c00f0030400d
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33bfce00ccf0e3fc8c0ef03bf0e
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 24728555217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0efc380c3303433200c03300304cf2
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 25368555217
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff380f3fc38ff2f03bcce0cc8c0d3c340c100c03f00f04cf2
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 88571297
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f40c100c3c30f0330c1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f03bf320ccb3323cc8cf2
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 152571297
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00c8c3df0f4cfd00040c100c3c30f0330c1
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 216571297
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3d33f7cfd03070c100c3c30f030c3d
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f038f32f0c8332cccbf32
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 280571297
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000ccf2ccc8f32fccbcf2
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 408571297
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333cbc0ef3f40fd33f433230f7c0c0307c3000c0c303033c3d
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 472571297
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0040c100f7c0c0007c3000c0c303030c01
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ccf20038c0e30cbc3233f7cfd00c8332
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 536571297
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0030cc8c32f0c8cf233f4c3df0f7c0c00c3c300307cfd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 728571297
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70c130f7c3d3033c0c00c0c30f0c00c1
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc0eccc8f3233f7cfd0ccbf32
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 792571297
noncomputable def c1103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004c0c00c0c30f0c3c0c
noncomputable def c1103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703d03070c100f4c3d
noncomputable def c1103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1103tll c1103tlr
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03800e33cbcf2c038f320ccb33230cbcfd00cb032f0cbf32
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tll_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tll.values = true := by
  decide +kernel
theorem c1103tlr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tlr.values = true := by
  decide +kernel
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1103tll c1103tlr (by decide +kernel) c1103tll_closed c1103tlr_closed
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 856571297
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f0c8332cccbf32
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 920571297
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f03b03330cccf2ccc8f32fccbcf2
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 1176571297
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cccf2f3f4332f3c8c3df0f7c0c00c3c300304cfd
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 88571497
noncomputable def c1107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a807acb801ee00032c24b9007acb8aae401eb2e24b9000058c000000006024b40000180aad00000602ab9000058c
noncomputable def c1107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a807a5e401ea00017924b9007a5e4aae401e9792ab96b3acb8aae5a76b2e007ae9dacb892e5aceb2e007aeb3acb8
noncomputable def c1107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523672718520) c1107tlll c1107tllr
noncomputable def c1107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800cbc50000000c8057258003d213d56000f486ab96b3a5e4aae5a76979007ae9da5e492e5ace979007aeb3a5e4
noncomputable def c1107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c96ed675257258f59d493d563d67525725e74ed493d563d3b525725bb4ed493d56ed3b524f55e74ed49
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590630346057) c1107tlrl c1107tlrr
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523672716772) c1107tll c1107tlr
noncomputable def c1107trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38019add000e3d66b54003bb59ad5000f9d66b54003bb4ead55c979d67524f55e759d49000e3d3ab54003e74ead5
noncomputable def c1107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eba769cba4b969da72eaae5a769cbaab9007a72e01e20001838003800389292e401e9cb807a807a72e
noncomputable def c1107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1107trll c1107trlr
noncomputable def c1107trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1725bb4e96b3d56000e5ad7258f4e96b3d563d3a5acf558000403aae5ace9cb807aeb3a72e5c96000100d725800396b
noncomputable def c1107trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d579d665acf55bb5996b5c979d665acf558f5996b5c979d3a5acf55e74e96b5c963d665ad725bb5996b
noncomputable def c1107trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053805570411) c1107trrl c1107trrr
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523674158894) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053805616457) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1aceb4ed007aceb2ed647ace74e769c3d380018000), (unpackWindows 7 3 5 0x3d6ab949723d56b92c0038000), c1107t⟩
theorem c1107tlll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlll.values = true := by
  decide +kernel
theorem c1107tllr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tllr.values = true := by
  decide +kernel
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523672718520) c1107tlll c1107tllr (by decide +kernel) c1107tlll_closed c1107tllr_closed
theorem c1107tlrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrl.values = true := by
  decide +kernel
theorem c1107tlrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrr.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590630346057) c1107tlrl c1107tlrr (by decide +kernel) c1107tlrl_closed c1107tlrr_closed
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523672716772) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trll.values = true := by
  decide +kernel
theorem c1107trlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trlr.values = true := by
  decide +kernel
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1107trll c1107trlr (by decide +kernel) c1107trll_closed c1107trlr_closed
theorem c1107trrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trrl.values = true := by
  decide +kernel
theorem c1107trrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trrr.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053805570411) c1107trrl c1107trrr (by decide +kernel) c1107trrl_closed c1107trrr_closed
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523674158894) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053805616457) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 152571497
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333cbc0ef0cbcfd30c8332f0f40c130f7c3c00c3c30c004cfd
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 216571497
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfd03070c100c3c30f0f0c3d
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbcf2f038f32f0c8332cccbf32
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 280571497
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0f30c1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f038003c00ccf2ccc8f32fccbcf2
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 408571497
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef00c33233f7cfd33c80c130f4c3c00c3c30f0f3c3d
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 472571497
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 536571497
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c100f4c3c00c0c30f0c3c3c
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef03833203f4cfdf3f4cf2
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 728571497
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc33f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 792571497
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c100f4c3c00c0c30f0c3c3c
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef03833203f4cfdf3f4cf2
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 856571497
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef0cc332f3f7c3233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 920571497
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc33f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1112571497
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc33f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 88595257
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b13800038239ce0000e0a273800038201ea000f584003800aac53c6e01aab1400a806fd610000fd48806b8400002010000000c806f5c000040c00000000600f5c00001800570000dfa00000f52a9d
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa807ac4b01ea00030ae37a8003c2b000037ea5580788dfabca000e01ea558f1b806f8eabd700011a880038003892000efd4a248078800050e00000190e080006a44382ae1a000224a378800353e
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3356651160450) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fd007a7ea401bc0018000), (unpackWindows 13 3 5 0x5eb83c6f1bd407a8015c36203c6b86b62789ce739c0038000), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3356651160450) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 88595457
noncomputable def c1120tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 12 0x82c5b355ed57b803977c1093b92f0a53ec2f6abdaaa20b16c006ad5ee082c5b2d5ed57b800114c000034a70a53ec0000356a210c5a400000120c0000000000018003972800000060082c4d000000684294fb0356af6aa8
noncomputable def c1120tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x95e1808010000049786020047a9b8d5c5677688b484800000200400000000030801004535677264cc07a9b8002127768431690424ee0c910c5a4e2b3b8324004531277264cc07a9b8b5c567768
noncomputable def c1120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16175801044800240) c1120tlll c1120tllr
noncomputable def c1120tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x294162356af54d9a5058af6abd53640071f5ad54528500008800695e26400022ee4c97899001cb80000ce146941620000d44690000049987888740000e0000a2e3d00003bb7918b8f40071e4ad545285
noncomputable def c1120tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x7a18ab5c56b5491e862b5715ad52438f42001b28b2d0e3d0bb930a2cb47a18a00212b549001cbd6772663e50c5a4351509f058b4a0ad71598bb62d282d5c5662ed001cb92772663e50c5a4bd5509f05
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 156825679966659309) c1120tlrl c1120tlrr
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 3458081309) c1120tll c1120tlr
noncomputable def c1120trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0xf25e181e124316900001090980071e00000140e0000380000c78480000e95e181e120e3d4b8acede5c400000001840e028b4a7ad5ed5c5862d29ed57b571610e3d48424ede5c400000f0c040e02
noncomputable def c1120trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x22d282b57aaa0c68b4a0b55eaa83180071e49dbc8ca6001c7d676f2329a2d282006a2a0c6001c7834af109880071f264bc4262000004992f0c1180000e0019c3c5e00003bb9330f1787a196000036496
noncomputable def c1120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 3535548486) c1120trll c1120trlr
noncomputable def c1120trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x220019c4c7b00008bb933131ed0c5a4bdab8ad3e001cb800000a0ae9416200004344b1e86592772614987a19759dc985260e3d0bb93265bc838f421095aa9160e3d0b8ad6aa4590c5a4356b8ad3e
noncomputable def c1120trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x294162356b86d5ba5058af6ae1b56e2d29ed57aab1430e3d484256ae54c38f52e2b5ab953001cbd676f1f46e2d29e006a2b1431e862927726942c7a18b59dc9a50b001cb9276f1f46e2d29eb57aab143
noncomputable def c1120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 34367022632772811) c1120trrl c1120trrr
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16031016999556850) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 156827604189278561) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 3 7 0xe2b5a084ad3571596b8acee4cc77264d6772493b93264bcacede1276f01a578e2b3b0849daf6ae06ad70d57b55abdaaf6abc6ad5e006ad6abd52d5ea80034a006a2000ce4978612bc3000212000068000100000600000), (unpackWindows 12 3 7 0x4316945a53c7a18b16941a5058871ea438f420039700008800e3c0000e00000), c1120t⟩
theorem c1120tlll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlll.values = true := by
  decide +kernel
theorem c1120tllr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tllr.values = true := by
  decide +kernel
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16175801044800240) c1120tlll c1120tllr (by decide +kernel) c1120tlll_closed c1120tllr_closed
theorem c1120tlrl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlrl.values = true := by
  decide +kernel
theorem c1120tlrr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlrr.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 156825679966659309) c1120tlrl c1120tlrr (by decide +kernel) c1120tlrl_closed c1120tlrr_closed
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 3458081309) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trll.values = true := by
  decide +kernel
theorem c1120trlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trlr.values = true := by
  decide +kernel
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 3535548486) c1120trll c1120trlr (by decide +kernel) c1120trll_closed c1120trlr_closed
theorem c1120trrl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trrl.values = true := by
  decide +kernel
theorem c1120trrr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trrr.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 34367022632772811) c1120trrl c1120trrr (by decide +kernel) c1120trrl_closed c1120trrr_closed
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16031016999556850) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 156827604189278561) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 152595217
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ef00fc320cc8cf230f7c3d00c30010304c32
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 280595217
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000f003f3cbf3233cbc0ecccbc3d0ccb0c100c00c130f4f32
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 408595337
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0380c100c000c3030c3d
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 408595537
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83c130f4f3d3cf00fc00c03f030f00c1
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30fcce3fcbc0efc3bfce
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 14680595217
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc0e0cc8cf2f00fc3d33f40c100c3c3030f7cfd
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 3288595217
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff03bc330cc8c32f0c8cf233f4c3df0f700100c3c300307cfd
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 4568595217
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c304c3d00c3c300307c3d
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc0ef0cff320ccb3323cc8cf2
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 5848595217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3d03f70fd03070c100c0c30f0c0c3d
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f033f0ccc0f33cbcf2ccc8f32fccbc0e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 9688595217
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f03bc3d33f40c100c3c3030f7cfd
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 10968595217
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30cfc33303833233cbc0e33f4c3df0f40c100c3c3000f7cfd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 12248595217
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f40c100c0c30f0c0c3d
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0330cc8cf2f03bc33
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 14808595217
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc8cf2f03bc3d33f40c100c3c3030f7cfd
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 16088595217
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0ccc0e0cc8cf2f038cfd30f7c3d0304030f0c3c0100f7cfd
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 17368595217
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf2f0c8332f03bc3d33f40c100c3c3030f7cfd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 18648595217
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc8cf2f03bc3d33f40c100c3c3030f7cfd
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 22488595217
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc8cf2f03bc3d33f40c100c3c3030f7cfd
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 792595217
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3333c8c0ef038c3df0f40c100c3c0100f4332
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 920595217
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf2f03bc3d00c00c130f4332
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 1048595257
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70c100f703d3333ccc00c00ccc3300c1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3cbc0e30cff320ccb3323cc8cf2
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 1048595337
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33fccccf2f03bf0e0304c3d00c030c3330332
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 1048595457
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc0e0304c3d00c0cfcf3f3c3d
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 1048595537
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03043c130f43fc00c03f033f0ffc
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfc33f3cfcce33c8ff2f03bfce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 15192595217
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc8cf2f03bc3d33f40c100c3c3030f7cfd
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1304611297
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf2f038c3d00c00cc0304332
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 14104611297
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf40cc03043c133c03f000c0c303cc0ff0
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcceff3803f3fcbc0e0ff433233cbf0e
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 88611397
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcceff3bc0e33c8ff2fc38f3d0f04c3d033003003c03f00304332
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 152611397
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf2f038c3d00c00cc0304332
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 216611397
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c8c3d0cf4f3d03043c100c00f0033003d
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0c0cccef338fcef038f0e0fc8ff2303bf0e
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 408611397
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333cbc0efc38c3d00c00cc0304332
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 600611397
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0efc3800330f433200c00cc0304cf2
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 728611397
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03043c130f4ff000c0cf00fc00cc
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcceff3bc0e0cc8cf23fcbf0e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 856611397
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccf2f038c3d00c00cc0304332
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1048611397
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f33bfcef038cf23fcbf0e3cf43c130f40cc00c00f00304332
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1112611397
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333cbc0efc38c3d00c00cc0304332
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1176611397
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200f4c3d3cf40c100c00f003303c1
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc3bcceff3bc0e33c8ff23038f0e
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1240611397
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3f33bc0efc3bfce33c8f3d0cc80c100c00cc30f4ff2
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1304611497
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x40fc33f3cfc03c30f000c3030ccc33f0
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3df0f4fc13307cc10f07fc1
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff20cc8f3200c8c32f0cbf32
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcce0c38f0efc3bfce
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 88611597
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf2f038c3d00c00fc0304332
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 152611597
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3d3cf40c100c03f003f03c1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcceff3bc0e0cc8cf23fcbf0e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 408611597
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c3fc38ff2f03bcce0cc8c3d3cf40fc00c03300304cf2
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 536611597
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0ff0e3fcbc0ef338f3d0cc80c100c00fc30f4cf2
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 600611597
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c303f33bc0efc3bfce33c8f3d0cc80c100c00fc30f4ff2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 792611597
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcceff3bc0e33c8ff2fc38ffd3cf4cfd030403003f03fc30f4332
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 856611597
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230f433d3cf40c100c00f003f03c1
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff38cce3fcbc0efc3bcce
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1048611597
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef038cf23fcbf0e3cf43c130f40fc00c03f00304332
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1112611597
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3fc38ff2f03bcce0cc8c3d3cf40c100c00fc0f04cf2
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1176611597
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230f433d3cf40c100c00f003f03c1
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f338fceff3bf0e0fc8ff2f038cce
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 1240611597
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcff0e3fcbc0ef338f3d0cc80c100c00fc30f4cf2
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1304635237
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2f038c3d00c000c0304332
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1304635257
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8c3df0f403200040c100c000cc0330c1
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0e033f0cffcc8cf20ccb3323ccbcf2
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1304635277
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d00c8c3203070c100c000cc030c3d
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf33cbcf2ccc8f32fccbc0e
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1304635337
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2f038c3d00c000c0304332
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1304635357
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0033c03323c0cbf0320c3c8303d000c80001000c0000c003043032
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1304635377
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cbc320ccbc0e00c8c3df0f700c00c000c0304c32
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1304635457
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00038f00e00cc8f032fc0c830f2000c800c10c0f40001000c0003c0c0043032
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1304635477
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbc3d30cbc3203070c100c003cc0f0c3d
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fcf23ccbf3233cbc0e
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1304635537
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcceff3bc0e33c8ff2fc38f3d0f04c3d0cf003003c003c0304332
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1304635557
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2f038c3d00c003c0304332
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 2968635217
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf33cbc0efc38c3d0cf40c100c033000f4332
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 3608635217
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3d0cf43c100c03f0030403d
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffce03cff0e33c8ff2f03bcce
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 3864635217
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0033c30f2fc0c803320003800320c0c800c1000c000010c0f4f032
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 5208635217
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff038003003c33200c00c130f4cf2
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 5528635217
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff038003003c33200c00c130f4cf2
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 6168635217
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8f3d0cc8cf203043c100c00f00fc0c3d
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f3003c30f00cc333fc3bcceff380f3
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 7704635217
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33cbc0efc38c3d00c03300304332
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 9368635217
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c833d3cf7f3d0304c3d00c03300c07c3d
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0e030c0cf33cbcf20cc8f32fccbc0e
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 10008635217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c833200c8f3dfcf4c32f0f43c130f430100c03f0030433d
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f3f33bfce033fff2f03bcf2fcc8cf23fcbf0e
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 10264635217
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf33cbc0e30f40300304332
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 11608635217
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffce0c0ff0e3fcbc0ef33833230f4f3d030403003c03f00f04cf2
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 11928635217
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03bf0e0c0c33200c00c130f4cf2
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 12568635217
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff38333fc38ff2f03bcce0cc8c3d3cf40c100c00f00f04cf2
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 14104635237
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dc0aaab80ed980087443b675521d10009d5587446cdc0aaaa81b372aaaaa0000000006001370000aa06cdc0002a800098008744
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9d555539000f55622d400980155393b6600554e4edb80088b50000000c8040005558201000e00222d4edbd5488b5
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83528166112) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaab138edbd5556aa00000aab13807682aac4e000e000da48003d55869200000190e080002b0438201da0001038edb80156aa
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76a9119df0000044667c0002b1199f01da044677c07682aabe26dda0001159b7682aa4566ddaaaa9158076aaaabe2
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31854341198) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020546864441) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5558aaaa005555502aaaa9000200018000), (unpackWindows 6 3 5 0xedb9db3002603b40038000), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83528166112) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31854341198) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020546864441) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 14104635257
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33cbc320ccbc0ef0f40c130f7c0c00c0c0cc004c32
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 14104635277
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3dc0c8c3203070c100c0c0cf030c3d
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff33cbcf2ccc8f32fccbc0e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 14104635337
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8cf2f0380c100c000c3030c3d
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 14104635377
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03800ff0c3cbf03200cc8000e0c0c8303d000c80001000c0300c00304f032
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 14104635437
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cc8cf2f038cff
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 14104635477
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0e0cc8cf203fcc3df0f7c3c00c0c3c0307c32
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 14104635537
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f04f3c00c03f030f00fc
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcceff3bc0e0cc8cf23fcbf0e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 14104635597
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf2f038c3d00c0c3c0304332
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15384635217
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33cbc0e30f40300304332
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 17048635217
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fcf0e303bc0efc38c3d0cc80c100c033000f4cf2
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 17688635217
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230f4f3d0cc83c100c03f0030403d
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffce03cff0e303bc0e3c3bcce
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 18648635217
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfd0cc8c3d00c3c300307c3d
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 20504635217
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff380fffc38ff2f03bcce0cc8c3d3cf40c100c03f00f04cf2
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 21784635217
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce03fff0e3fcbc0ef338f3d0cc83c100c00c130f4cf2
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 23448635217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fff0e0fcbc0e333833d0cc80c100c033030f4cf2
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
