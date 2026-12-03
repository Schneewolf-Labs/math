import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c1303M : Machine 4 := unpackMachine4 15256665207
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce30cf0f2c0c80f20338c0dcc04f01c004000f0000010c04032
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 15256673207
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30ccc3f0338cf2f3cb03300c8c0df0340010003c000c040f2
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 15256697207
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc03203c80ce0c0400d0003c000004c0d
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 15256705207
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc0f200380ce0c04c0d0003c000004032
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 15256713207
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f00cc0f20338c3330343010037c000000c000004032
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 15256729207
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20338c330c04c3d0003c000004032
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 15256737207
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c070010003c000007c01
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce30cc0f2f0f4032c0cb0f2
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 15256745207
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc833d3cf7f3d0c04c3d0003c000007c3d
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc33f0ccc3f0338cce03c8cf2f3cbcce
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 15256777207
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c80f203383c130f40010003c000c040fd
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 15256785207
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20338c330c04c3d0003c000004032
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 16536641207
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce30cf0f2c0c80f2033bf01cc04f01f00400000070010c04032
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 19096689207
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff383cce0cf3830ce033c800ce033380c3203c34003200c04000003000000100c3400f2
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0f0fc333f3ffccfcf33cfcc303f3fcccf3330fcccfc333c0cc3c330ccccf0f3
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 19096769207
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0c3380032003c80cf200c04033d000000cc0000040f3d
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcfff30c0fc333f3c3ccfcf30ff3830333c0ccf3f3
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 2463041207
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c800320cc073301300c800010c004c0c000000c000333033001
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f0cccf3333cc03c3033cc0cc0cce00338c0ce333380333
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 3743041207
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2f03040032c00cbc001000000001c0004c0c1
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cbccf20f3cb0cf23c3cbf0f2033c8ccf2
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1317tll c1317tlr
noncomputable def c1317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0330c0cf00ceff3cb000e00338c033
noncomputable def c1317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3ff00f30ccfc3333c03c330f
noncomputable def c1317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1317trl c1317trr
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317trl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317trl.values = true := by
  decide +kernel
theorem c1317trr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317trr.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1317trl c1317trr (by decide +kernel) c1317trl_closed c1317trr_closed
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 8863041447
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf2ccc040032300c80001cc0040c3c00000c03c330f03301
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f0cccf3333cc03c3033cc0cc0cce00338c0ce333380333
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 8863041467
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38fce03c80ce3338c320cc8001000003c00c8f32
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cff3ffccc0ffccccf3f0cc3333ccfcf3
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 15263049207
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc37300d0cc373301cc00433010c034000133300fcc030300000030000f0003c3003001
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccff303f0ccfc3333cc0cc0333cccccccce303380cce333c8c032303c80cf2003383033
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 15263057207
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00dfc037c00130307c0c1fc300000100003f0003c3030001
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cb30f23c3cbf0f2000cb0032ccc34f30dfcc3430f2
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033f00cf000e0033b00cecf3c8fcf2333cbccf20f3cbfcf2
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc333fcccfcf33ff0cccf03f00ccf033330ccff03f
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 15263065207
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c800320cc37330d300c800010c034f0c000000f0003f303300d
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff333f0cccf3333cc0fc3033cc0cc0cce00338c0ce333380333
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 15263097207
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d3034f0df303fc00003c00fc00001
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f30cc33303c80ce0f38f33
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 15263105207
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c8c0d3c34032f303fc00003c00fc00001
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f30cc33303383ce00ccf33
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 15263113207
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34032000400d3037f00f303c000000c003c03fc0
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33ccff300fcc330ccc3ce03c80ce00ccf33
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 15263129207
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c3d3cf4032f303fc00003c00fc00001
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33ccff330fc33303383ce30ccf33
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 15263137207
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x323c304033d0ccf400010000030c03c30030c1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3c0cc033300cfc30ce3003bc00e003383033
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 15263145207
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcbf0320ccf4f33dfccf400013c0f4f0c000003f000fc303f03d
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f00ccff03f0ccfff0ce0c0cc00cefc3c80cf23c33bf033
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 15263153207
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce0cc80f23cf4c3d0cf4032ff03cc03f03f000003c003300001
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3fffcfcf33fccc3ffccc3333cccc330f38fcef0cccf3
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 15263177207
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd00c83c130f4f3df303fc00003c00fc00001
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f30cc33303c80ce0f38f33
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 15263185207
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c3d3cf4032f303fc00003c00fc00001
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33ccff330fc33303383ce30ccf33
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 16543041207
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f00ccc033f0c0cc00ce0c338f033300380032033c830c10000000013c307c00e
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 1189569427
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f80fc0003c0030f0001
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 1189585427
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f80010003c0030f0c3d
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 15269441527
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff00ffc3c3f003fc0cff0f03c003f00fc00000003c00c0f030fc
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc00fe0c0cc30ff000c803f23fff0000103c040ff2
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 19109441527
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30100cbffc0ff0ffc00040fc33f0c3c00003c0f0f3cfc
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cccfe0fc80fef3f8c3f
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 1189489547
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ffc0004f3c000030030f0cfc
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3fe00c833203f8c33
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 22949441587
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe30cc3c10000c3c0004032
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 1192689547
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c010304001000003cc0f3001
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3f803e3034032c0cb03e
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 1192769327
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43cc00003000330001
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3fe00c833203f8c33
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 1192769427
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f80fc0003c0030f0001
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 1192769547
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f83c100000fc0004c3d
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 1192777207
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f8c3d00000010f040fd
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 8872793207
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfd3ff4c3d00003000004f3d
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3303f83fe30cccf3
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 15279177207
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f8c330f04c3d0003c0000040fd
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 2485441227
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c04cf01c0004c00103c04c3c03003003c0000030000c0f000001
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c00fec03f8303300fcb03f2cfc040032c00c8c3f2
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 2485441247
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c07000103c070f0130f00c00c0000003c0c0f000001
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f00fe0c0cc30cfc0fc8c3f2cfc04003200fc800fe
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 2485441267
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf010fc07000103c070f0130f00c00c0000003c0c0f000001
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f00fe0c0cc30cfc0fc8c3f2000cb003200fc800fe
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 2485441367
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc8333203cc80032000040f010c0c80fcc00f30c3cc30030000000f000fc030330cfcc
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c30cf0cf3c3ff30cfccf3f33ffccf0330fff830330cff80ff2003f830fe03ff8f0f3
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 2485441387
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03f2003f83033000040f010000003c0300300032
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 2485441467
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c30333c0cc30fe00fc800fecc3f80032000040f0100ff0000000f00c03c30ff33032
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 2485441587
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3200fc8cffc000040f01300f0c0fc0000003c003f00c3fc
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ff30c33c33cf0c0cc30f3003f803fe03ff833f3
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 3765449207
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c043f01300040f01c3c04c3c00000403c0000030000c0f030001
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c00fec03f8303300fcb03f2300340032c00c8c3f2
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 3765457207
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004fc000043c000000c0c3033c0
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c343c1cc04f01030400d
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1354tll c1354tlr
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3fe03fb0fe30cf3f2c3c83f200cb0cd0f373cd03c803e
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 3765465207
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3730d3c04301cc0700d00073c03f030c000000c00f03001
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cf0fe0ff8c0f00f83f2cfc80f2cf34032c3c80fe
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 3765473207
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc070010c04fc000003c0cf00001
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f3730d003700d0c340cd
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1356tll c1356tlr
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cc0f0fcc00f033cc33c3f8033cfc80f2c3c83f203f80f3
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 3765489207
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c0043c0cf00fc03c000c0000300030030c0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700d0c3730dc3073c10c073013c0400d
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03f83f2cfc803eccc80f200cb0320ccb0f2
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf30ffb3fe30ccff3
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 3765497207
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04001c004c010f033c000000c0c300fc0
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cc370cdcf3700d3c070c1cf0430d
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f803e0cf80fec3c83f20ccb33203cb3f2
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 3765513207
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03f2003f8303303c04c00d0000003c0000040032
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 3765529207
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c33c003200fc800fe000040f0100003300000f00c03d
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 3765537207
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f007fc000070010f033c00000cc0f300fc0
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7fc1c0f4c3d3307cc1cc04f01fc04fc1
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8ffdfff403233f7cfd3cf7f3dc3f73fd
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc33303cccf03fb0fe0fcb3f2c0fb3fe
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 3765553207
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f73fd0cf4f01c0f733d0c04001c0073c000003c03f03301
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fccc3333ccc0f0ff80fec3f83f203cb0f2cfcb3fe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 3765569207
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd0cf733dc3f73c1cc04f01c30703d
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe00f833e03f83f20cc80f2c3cb3f2
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 3765577207
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff433dccf70fdcf04fc103070c1330703d
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33e0fcb3f20cc80f2c3c803e
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf30ffb3fe30ccff3
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 3765585207
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc04c03d03c070f01f3c040001c000703c00000003c0f0f03c001
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cfc03f830333c03f03f2f0fcb30f2c00c830f200fc800fe
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 3765593207
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3200fc8c0fd30ff4cffd000040f010000003c003f00c03d
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ff30c33c33cf0c0cc30f3003f803fe03ff833f3
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 5045449207
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30dcc37301c0043013c073c03f00cc000000c00f00001
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc33c3fb3fe303f3f2c0fb0f2c0c80f20fc80fe
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 5045457207
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc343c10c34f010c073010304001cf00fc0330000003030c00f03001
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcffb0fe0ff8c33c0fb3f200fb0f2c0c80f20fc80fe
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 5045465207
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d00c8f010c073010c34fc000043c00000cc0cf03001
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303f03e03f83f203cb0f2cfcb0fe
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 5045473207
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0320c373013c0730dc004fc000043c00000cc0cf00301
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f330cc0f3303c0fec3fb3f2c3c83f2c0fb3fe
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 5045489207
noncomputable def c1371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc0000300030003c0
noncomputable def c1371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320c3730d00c800d0c073013c0700d
noncomputable def c1371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1371tll c1371tlr
noncomputable def c1371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0fb33e03f83f2ccc80f2c3cb3f2
noncomputable def c1371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c1371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1371trl c1371trr
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1371t⟩
theorem c1371tll_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tll.values = true := by
  decide +kernel
theorem c1371tlr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tlr.values = true := by
  decide +kernel
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1371tll c1371tlr (by decide +kernel) c1371tll_closed c1371tlr_closed
theorem c1371trl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trl.values = true := by
  decide +kernel
theorem c1371trr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trr.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1371trl c1371trr (by decide +kernel) c1371trl_closed c1371trr_closed
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 5045497207
noncomputable def c1372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073c00000cc00f00fc0
noncomputable def c1372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320ccb30dcc04f010c34032
noncomputable def c1372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1372tll c1372tlr
noncomputable def c1372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb03ec3c83f2cfcb33e
noncomputable def c1372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c1372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1372trl c1372trr
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tll_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tll.values = true := by
  decide +kernel
theorem c1372tlr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tlr.values = true := by
  decide +kernel
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1372tll c1372tlr (by decide +kernel) c1372tll_closed c1372tlr_closed
theorem c1372trl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trl.values = true := by
  decide +kernel
theorem c1372trr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trr.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1372trl c1372trr (by decide +kernel) c1372trl_closed c1372trr_closed
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 5045505207
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3203c04030d000c803c00000030c00f3000001
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c33330c33c0cfe300f8c33e003f83033
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 5045513207
noncomputable def c1374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c03203c04030d03c3433c00ff003cc00000030c000f000001
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e003f8c03e330f8c33e003c803f2330c8c33233cc80ff2
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1374tll c1374tlr
noncomputable def c1374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc0c330f0cf3c3333ff83033033f8ccfe30ffb3033
noncomputable def c1374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c3c0f0c33c3ccfccfcf3ff3cfccf30f3cf3cc300f
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1374t⟩
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tll.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tlr.values = true := by
  decide +kernel
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trl.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trr.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 5045529207
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d00c8f010c073010cf4fc000043c00000cc0cf03001
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303f03e03f83f203cb0f2cfcb0fe
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 5045537207
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d33073013c04fc1c004fc000043c00000cc0cf00301
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc33c3fb3fe303f3f2c0fb0f2c0c80f20fc80fe
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 5045545207
noncomputable def c1377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f03fc000043c00000cc0f3033c0
noncomputable def c1377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323cf7f3d00c833dcc04f01fc0733d
noncomputable def c1377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1377tll c1377tlr
noncomputable def c1377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3fcbff2c0f83f2c3c8cf2f3cb3f2
noncomputable def c1377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fcff8c33303cccf
noncomputable def c1377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1377trl c1377trr
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377tll_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tll.values = true := by
  decide +kernel
theorem c1377tlr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tlr.values = true := by
  decide +kernel
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1377tll c1377tlr (by decide +kernel) c1377tll_closed c1377tlr_closed
theorem c1377trl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377trl.values = true := by
  decide +kernel
theorem c1377trr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377trr.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1377trl c1377trr (by decide +kernel) c1377trl_closed c1377trr_closed
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 5045553207
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0320cf73013c0733dc004fc000043c00000cc0cf00301
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fccc3333ccc0f0ff80fec3fb3f2c3c83f2c0fb3fe
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 5045569207
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cf00fc00004cc000000c0c3003c0
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320ccb33dcc04f010cf4032
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb03ec3c83f2cfcb33e
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 5045577207
noncomputable def c1380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc0000700133003c000000c0c3033c0
noncomputable def c1380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332ccf4032c0c8cc13c040c1c30433d
noncomputable def c1380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1380tll c1380tlr
noncomputable def c1380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f833eccf80fecfc803e03cb0f20fcb03e
noncomputable def c1380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c1380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1380trl c1380trr
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1380t⟩
theorem c1380tll_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tll.values = true := by
  decide +kernel
theorem c1380tlr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tlr.values = true := by
  decide +kernel
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1380tll c1380tlr (by decide +kernel) c1380tll_closed c1380tlr_closed
theorem c1380trl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trl.values = true := by
  decide +kernel
theorem c1380trr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trr.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1380trl c1380trr (by decide +kernel) c1380trl_closed c1380trr_closed
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 5045585207
noncomputable def c1381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7f609aea6b7bd826ba9ad0000000880400026ac20103e09aea6b40458019d587c160067561f058135d58000000004000000135610ec1604d7563b058019d58
noncomputable def c1381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x804d56c8007d753ec222ec000329a0bb0000ca600080026ab8002000058a00019d4de4bbd8033a9ad03e00cea6b5fd8033a9ad82ec0000e0a0bb0009a9e
noncomputable def c1381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 540256685) c1381tll c1381tlr
noncomputable def c1381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xef6000657a97638000483ef6004d57a80f800195ea7f6000657a9fdee753ec2ef7b9d4fb08007e753ec27f7b5d4fb0bbded753ec203fb9d4fb09fd801355ea
noncomputable def c1381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f058000b67ec160002d9fbde833a84f01160026d5fb058009b57001e0cea13c0fe833a84f03fa9aea13dfdea6ba84fef7a9aea13dfde833a84f
noncomputable def c1381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265347) c1381trl c1381trr
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68408393410) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x19d26ba003204d40048000), (unpackWindows 13 3 5 0x77bd7f7a07f60bb77b07f6007c0007f60b7c16022c0020000), c1381t⟩
theorem c1381tll_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tll.values = true := by
  decide +kernel
theorem c1381tlr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tlr.values = true := by
  decide +kernel
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 540256685) c1381tll c1381tlr (by decide +kernel) c1381tll_closed c1381tlr_closed
theorem c1381trl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381trl.values = true := by
  decide +kernel
theorem c1381trr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381trr.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265347) c1381trl c1381trr (by decide +kernel) c1381trl_closed c1381trr_closed
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68408393410) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 5045593207
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c0cf30c33c00fe300f8c33e0c0cc003203c04033d00f0000000c3003cc00000403f2
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 8885441467
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00003c000f3c3c
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c32f0c83013ff3ffc0004032
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3fbff2f3c83f23fc80fe
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 10165537207
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d3c04301cc04cc1c004fc000043c00000cc0cf00c01
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcff80fec3f8c33cfcb0f20fcb032ccf403203cb03e
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 15285441247
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f01f3c070001f00040f01f0f00f00c0000003c0c0f000001
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3ff00fe0c0cc30ffc0fcbc3f2000cb003200fc800fe
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 15285441327
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30ff000c803f2003f8f00c00004000c0000003c00c0300f01
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 15285441367
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc3cc30ff0c00330f00c0000003c003f00fc0c
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80032030c800013f330f3cc3ff300f01
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033003f80cfe00ff8333e03fc8303e0f0f83f3e
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc3cff0cffc3cf30cccc3f330c3cc30ff
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 15285441467
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c07f3fc0000433fc0000003c03c0f0f3fc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc3033fc0ccf0fefc0c803f2003fbf0fe
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 15285441487
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf013cff3f3fc00007f03c0000003c03c0f033fc
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fff0fe00fc800fe3c3f83033
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 15285441527
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc0fff003fc0cff0f3fc3c0f030fc0000003c003f00f0fc
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff00fc80ff2000040f01000c800fe
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 15285441567
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c040ffc3fff000013c3f003fc0000003c03c0f0f3fc
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff0c3f833fe00fc80ff2003f83ffe
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 15285441587
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03f2003f83033000040f010000003c03c0f00032
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 16565449207
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x433c0ccf00f3c0c0f00c3c000003c00000f03c3c0
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d0fc073f013fc04cf013c0040f01c3c07cf01
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f2000cbc03200fc83f0dc3c34cf0df3c373f0d
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff0c0cf30330c3fcc0fef0fc800fec03fbc0fe
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 16565457207
noncomputable def c1394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010c07fc000070010f033c000000c0c300fc0
noncomputable def c1394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3400dc037c0dc3043c13c07f0103073c1
noncomputable def c1394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1394tll c1394tlr
noncomputable def c1394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb3cdff34032c337ccd3c37f0d03343cd
noncomputable def c1394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3330fccff03fb0fe0fcb3f200f83fe
noncomputable def c1394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1394trl c1394trr
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1394t⟩
theorem c1394tll_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tll.values = true := by
  decide +kernel
theorem c1394tlr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tlr.values = true := by
  decide +kernel
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1394tll c1394tlr (by decide +kernel) c1394tll_closed c1394tlr_closed
theorem c1394trl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394trl.values = true := by
  decide +kernel
theorem c1394trr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394trr.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1394trl c1394trr (by decide +kernel) c1394trl_closed c1394trr_closed
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 16565465207
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fc0ff003c00000cc0f3033c0
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc37c0d0c34f01f004301cc07f01
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3c8032fc37ccdff37032
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ff3fec0f80fec3f8c33
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 16565473207
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f013007c010c07fc000073c000003c03f03001
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f334fcdff34f0dfc3430d3037c0dcc34ccd
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f303fb0fec0cf3f23fcbcf2c3c8cf20fcbff2
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ff30ffc3f0fcf3f3c0ff0ff
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 16565497207
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf004301000700130073c03f03cc00000cc00f03fc0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c34c0df03430dff0400d3c07f01f30700d
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fb33ec3c83f2cfc8332ccc8032f337fcdc0c80f2
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcff330fcf3f30ccf33c3f83fecff8cf3
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 16565513207
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17b70000382011698b31b66e5a62cc6d012698b1d848bd800075972f60001d666e9a62c76122ea0002c940000002201000098b08048bd813163800000000400000013161072f604c58e1cba8000b25
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116005b75e6e58016dd701160026b1c93745989af74dd16626be6e58009ac70116000120dd3701315b2db8e000120c00201315b25edc002627800200098ae24dc04c56c800245989af
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872330) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b00048000), (unpackWindows 11 3 5 0xe5ec8bdcdd30126bdb9d37126e9b96022c0020000), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872330) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 16565529207
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc003200fc800fe000040f0100003f00000f00f03d
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 16565537207
noncomputable def c1400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f03fc000043c00000cc0f3033c0
noncomputable def c1400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df304fc1ff07f010c073013c04cc1
noncomputable def c1400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1400tll c1400tlr
noncomputable def c1400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb03203cbcfdccf4f3dfcf7ffd
noncomputable def c1400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccc3f33ff0fecfcb03e03fb3fe
noncomputable def c1400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1400trl c1400trr
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tll_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tll.values = true := by
  decide +kernel
theorem c1400tlr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tlr.values = true := by
  decide +kernel
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1400tll c1400tlr (by decide +kernel) c1400tll_closed c1400tlr_closed
theorem c1400trl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400trl.values = true := by
  decide +kernel
theorem c1400trr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400trr.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1400trl c1400trr (by decide +kernel) c1400trl_closed c1400trr_closed
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 16565577207
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c07301c007fc00007c01cf03cc00f030c000000c03300fc0
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fdccf7c3d0cf4f3d3f043c1cf04cc103070c1f307fc1
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c8332cccb0f200c8ffdfff43fd33f7cfdcff7032
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fccf33fccf3f30cc3fecff80fe0cfb33ec3f8f33
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 16565593207
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03f2003f8303303c04f03d0000003c0000040032
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 17845441227
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01c3c070001cc330000130004c3c03003003c0000030000c0f0030cc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3ff00fe3c0f800fe0c0cc03f2c0fc800320fc073f01c00c8c3f2
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52993) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52993) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 17845441287
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc033030cccc330c3c00000003c0c0f0000cc
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3233c043f01cfc040f0130f300001c00070f01
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe3c0f800fec03f8c3f2cc0c803f2c0fc8303e
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3ff00ff0c3fcc03f0c0ccf033000fc00ff
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 17845441327
noncomputable def c1405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc3c33f0c3330c0cf0303c00000300003030c
noncomputable def c1405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2ffcbf3203cbcf200cbc32ff300010c04332
noncomputable def c1405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1405tll c1405tlr
noncomputable def c1405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfffe30cfc33f3f83fefcf80fe33f8ffe
noncomputable def c1405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3ff3ccff3ffccf3f
noncomputable def c1405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1405trl c1405trr
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tll_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tll.values = true := by
  decide +kernel
theorem c1405tlr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tlr.values = true := by
  decide +kernel
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1405tll c1405tlr (by decide +kernel) c1405tll_closed c1405tlr_closed
theorem c1405trl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405trl.values = true := by
  decide +kernel
theorem c1405trr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405trr.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1405trl c1405trr (by decide +kernel) c1405trl_closed c1405trr_closed
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
