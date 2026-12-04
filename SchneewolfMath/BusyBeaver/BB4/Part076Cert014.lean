import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c1296M : Machine 4 := unpackMachine4 16769895387
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4c3200c40f130f40cc3330c0c0003c00f033ccc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0fc830303c8cf2f3c803f
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 16833895387
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c830303300310003c003030c3d
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 16897895387
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc3203c830303300310003c003030c3d
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 17025895387
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c830330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 17089895387
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c830330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 17153895387
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc03030f0c3c03f000000c00f0000c0
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3203c83033cf40320cc403d30f4c32
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 17217895387
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0030c0cf323cf4c3203c80313c300ccf300000f003f003030c3d
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 17345895387
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf300c0c3c300c00003c00fc00cc0
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc80f20cccf3d0cc4c3d0cf4c32
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 17473895387
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d30cbccc00c4c3df0300cc0003c003030ccc
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccc03f03c8cf2f3c8c3f
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 17537895387
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d30cbccc00c4c3df0300cc0003c003030ccc
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ccccf303c8cf2f3c803f
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 17665895387
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c300c00003c00fc03cc0
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20cccc320cc4c3d3cf4f32
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 17729895387
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f40313333ccc03c7f0cf030f0cf300000f003f0030300cc
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fc33300ffc3ff3c80f233c8f3230cbc32fcc83f2
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 17793895387
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c833330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 17857895387
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x313030f0c0333cc00003c00fc03fc0
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fcc0f23cf4c323cc8333
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 16641903387
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3d0fc4c3d03f7fccf330fccf030000f000c0c3330031
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffff200ffc3f0fc8cf2f3cbc32fff4c3203c8ff2
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 16661111387
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c80ce30c8c3d3cf4f323c33cc030303000003c00fc00031
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 16693111387
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33fc03033cc00003c00fc003c0
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f203f8c320cc4c3d3cf4f32
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 16648319387
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c32f0300310003c003033031
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccfff03803f33cbcf23038c3f
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 16670719387
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2303803f00c4c3d0003c003030c32
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 16677119387
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f230f803f00c4c3d0003c003030c32
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 16680319387
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f40310003c003033c31
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffcfe30fbc3e33f803f
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 16683519387
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0f80f230f803f30c8c3df0f4c0c0003c0000c7c32
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 16699519387
noncomputable def c1318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0003c003030ccc
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fc80f2f0f4c32f0c8cf2
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1318tll c1318tlr
noncomputable def c1318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe30fbc3e03fbcfe
noncomputable def c1318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcf3f30ffc3f0cfff3f
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tll.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tlr.values = true := by
  decide +kernel
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318trl.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318trr.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 16702719387
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f230f803f00c4c3d0003c003030c32
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 18004967387
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cf0303c8c313cc40ce3c330c030303000003000cc00031
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 18008167387
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cf0303c83313cc40ce00c4c0c3c333000003000c300c31
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 18036967387
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc033c0c0f230c43313cc40fe
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 18040167387
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc3f330cccc30f0c33333c0c0333000003000c300c0c
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0ccc33f0c3f203f83f130c4f3103c8c03
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 18113775387
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c400dc037c0c0000c003030031
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc03c3c8cf2f3cbc03
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 18113815387
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fcc00d300c800f20c0300031000003000cc000000d
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 18113895387
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dccc33300c0cc300031cf3000cc00f30030c0000033000cc300300c
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f000fc3303ccc0cc03f0c00c0cf2333c800f230cf4c032303cb3003
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 18113911387
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc03c3c8cf2f3cbc03
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 18625815387
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f30340f200ccc0c00c7c000000c00003000d
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 18625823387
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f230cc0310003c00303000d
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 18625895387
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf300c0c3c300c00003c00fc00cc0
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cc3333cccf3d0cc4c3d0cf40f2
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 18625903387
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3d0fc4c3d03f7fccf330fccf030000f000c0c3330031
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffff300ffc3ff3cfc3333cc3f2fff40f230ccff3
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 18708967387
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f310c30f0c00003003030031
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc333ccccceffc40f20338fce
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 18740967387
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c310cc7f313c303cc00003c03030031
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc330cccf3333f83fe3fc7ff103c8ffe
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 18750567387
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fcc3333fbcfef0c4000303003103cbc33
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 18753815387
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340313034c0c0003c000033c0c
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc33f0c80f200cfc33
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 18753823387
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300ffc0df0c80f200c400d0003c003030c0d
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 18753919387
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc03ff0fc0f2f0f7c3200c4000f000c0c30f4c33
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 24833871387
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fcc3033c0c0000cc03f00f0c
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03f30fcf3f3fc80c30cc80f233c83c3
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 25204967387
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20f33fcc00c7f0c0333c0c0000c0c3c33ccc
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3f3ff833330f8f3e33f80f3
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 94575427
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c03030c0f3033000003000f003f00
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c340f20338f3100c4c310cc4c0d
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 222575427
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0d03c80ce30f00310003000f000c31
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 414575427
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f30c0f3033000003000f003f00
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338c0d00c4c313cc4f0d
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 478575427
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f30c0f3033000003000f003f00
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338c0d00c4c313cc4f0d
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 542575427
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc030f0f00fc030c0f00030000030003003300
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c03203c80ce0034c0d00c4c313cc4f0d
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 606575427
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc303cc030f33000003000f003f00
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0ce000cf0d30c4f3130340f2
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 734575427
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f30c03303cc0cc03f000003000f0000c0
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf0d03c80ce3cc4c0d00c4c310cc430d
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 798575427
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0ccc0f23fc4c0d033803130c7c00000300030f0cf1
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 1054575427
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c03030c0f3033000003000f003f00
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333c340f20338f3100c4c310cc4c0d
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 1182575427
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f30c0f3033000003000f003f00
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338c0d00c4c313cc4f0d
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 1246575427
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce0ccc0f33034f0d00c4c313cc40f2
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 126575427
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3130340f230f00fc0003000f000031
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 190575427
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c3033400d30340f200c403c30f0c000003000f000c31
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 254575427
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0d03c80fe30f00310003000f000c31
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 446575427
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff030c0f3033c00c033000003000f003f00
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c340f203f8f313cf003130c4c0d
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 510575427
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c340f203f8f3100c4c310cc4c0d
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 574575427
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc0ff003c03303cc0cf03f000303c000003000cc030c0
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c33c3433203c8f313034c313cf00310cc430d
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 638575427
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe000c3033034f0d00c4c313cc40f2
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 1086575427
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f033c0cc03f000003000f0030c0
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf0d03c80fe0cc4f313cf003130c4c0d
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 1278575427
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0d03c80fe30f00310003000f000c31
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 65799427
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c00f0f2f0340f233c8031c0c4c3c0003c00f0f0c0d
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 385799427
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0d03c800330f00310000c00f00000d
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 478599427
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3c00c7cc00003c00fc00c3c
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c303cc0c0ce3034f0d03cb003
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 510599427
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f3c00c4c31f303fc00003c00fc00c3c
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3cc0f0c30f0c0fe3034f0d03cb003
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 1857799427
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310003c0030f0c0d
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 8257799427
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310003c0030f0c0d
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 9537799427
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310003c0030f0c0d
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 10817799427
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03003c00300c80f2c00c0310037c000000c0030f0c0d
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 21057799427
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c40c00003c00fc03cc0
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc033c340f2c00f303
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 22337799427
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d0c3f00031003c4303c00000f000fc000f03c
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f0c00cf003000fcc0030033400f200fcbc003
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 23617799427
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310003c0030f0c0d
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 788999427
noncomputable def c1371tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f03f003fc00303c0cc00f30000000f0003f0000f00
noncomputable def c1371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf10c3c730f10f3c73331cc0c40c31cf0c73f31
noncomputable def c1371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1371tll c1371tlr
noncomputable def c1371trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccce0f03400f230338300dccfc43ff1cffc40c0d
noncomputable def c1371trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3300cccc33303cccc03330f380fce33f38cc33
noncomputable def c1371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1371trl c1371trr
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1371t⟩
theorem c1371tll_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tll.values = true := by
  decide +kernel
theorem c1371tlr_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tlr.values = true := by
  decide +kernel
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1371tll c1371tlr (by decide +kernel) c1371tll_closed c1371tlr_closed
theorem c1371trl_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371trl.values = true := by
  decide +kernel
theorem c1371trr_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371trr.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1371trl c1371trr (by decide +kernel) c1371trl_closed c1371trr_closed
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 792199427
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc40031cc0c403313f300303c00000f0003c300333c
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc0cce33338c033003c80cf2cc034330dccc34c0ce
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 795399427
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0df034c31303430d00c4c3cf0f0cc00003c00f303031
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf0cef3c80cec0cc0f2c3c8f320ccb332fcc8cf2
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 827399427
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df034031c0c4c31f0f0cfc0003c0030f3cfc
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfff203fb0fe0fcb3f2c3c8cf2f3c8ff2
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 1025799427
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c00c4fc0ff00c3c3303cc00003c00fc003c0
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f303cb033303430d3c37333
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 8897799427
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ff00c3c3cf3f000003c000c03cc0
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3333c340f2c0cf0f3
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 10177799427
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c7cc00003c00fc03fc0
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3333c340f2c0cf0f3
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 11457799427
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33cc3f3c0cc33203c80f33034c3c00c4cc00003c003f0030d
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 21697799427
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf0031f3003c00003c00fc03fc0
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33cf3f33fcf3333c340f2c0cf0f3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 1815427
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c400d303403c0000c00f000c3c
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 1823427
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf20034c0d30f0000f000031
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 78631427
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 398631427
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 462631427
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 590631427
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 1038631427
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33300380333c3433130340f23cf3cc030f3f000003c000300031
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 1230631427
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e00cc0f300c4c0d0003c0030f00f2
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 94631427
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 158631427
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 222631427
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000cc0d00c80f230f00310000c00f00000d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 286631427
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 414631427
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 478631427
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 542631427
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000cc0d00c80f230f00310000c00f00000d
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 606631427
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f200380310003c0030f0c0d
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 734631427
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00ccc0d00c80f230f00310000c00f00000d
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 798631427
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33303380f200383ce3fc4c3133c4c3c0003c0000c4c0d
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 862631427
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330c80f200380310003c0030f0c0d
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 926631427
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc000e000cc3033000c4300d00000f0000c0f000f2
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 1054631427
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x380333c3433130340f23cf3cc030f3f000003c000300031
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 1182631427
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f200380310003c0030f0c0d
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 1246631427
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e00cc0f300c4c0d0003c0030f00f2
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 126631427
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c3303403203c8c3c00c7c000000c0000f000d
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 190631427
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030cc0d00c80f230f00310000c00f00000d
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 254631427
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f80310003c0030f0c0d
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 446631427
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030cf0d00c4c0d03cbcc030f03000003c00fc00f3c
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 510631427
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030cf0d0cc4c0d03c8c3c3cf3f000003c00f300031
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 574631427
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc80f200f8f0d0034c0d0c34032
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 638631427
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c300f8f0d03c800300c4c3c3cf3f000003c00f300c0d
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 766631427
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0f200f80310003c0030f0c0d
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 830631427
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0f200f80310003c0030f0c0d
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1086631427
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303c803e30340310cc4f0d30f03c0ff03f000003c00f300f3c
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 1278631427
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c803e03cc0310003c0030f0c0d
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1281839427
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30340f230f0000f000031
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 2561839427
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30340f230f0000f000031
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 3905839427
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 4225839427
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 4289839427
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 4353839427
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 4865839427
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33203c80330c34f0d0cc400d3034032
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 4929839427
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf300fcc0033003f003fc00ccc03f0000f00330000000030003c0033c00
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc400f13ccf030fc0f3f0f03c0f0f3fcc0fc3033cc00c0f0fc3c
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33400323f034c30d3cc340c0d33034300d00034c00d3c0343c0d
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f0f0cc03330003c03f2000ccc332030c8cc32003c83033
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 4993839427
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00310000c00f00000d
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 5057839427
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3003c03300c80f203cc0310037c000000c0030f0c0d
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 5185839427
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2000c0310003c0030f0c0d
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 5505839427
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2000c0310003c0030f0c0d
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 5569839427
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2000c0310003c0030f0c0d
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 5633839427
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 6145839427
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cc3333c3433130340f23cf3cc030f3f000003c000300031
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 6273839427
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f200cc0310003c0030f0c0d
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 7681839427
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30340f230f0000f000031
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 8961839427
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30340f230f0000f000031
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 10305839427
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 10369839427
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 10433839427
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 10497839427
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 10625839427
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 10689839427
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 10753839427
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 10817839427
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 10945839427
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00310000c00f00000d
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 11073839427
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c0030f0c0d
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 11137839427
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc000f0c0cc00f2000ccf0330c034003100034f0000000030000c0f00032
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 11265839427
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f200ccf0d0cc400d3034032
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 11393839427
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00310000c00f00000d
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 11457839427
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3003c03300c80f203cc0310037c000000c0030f0c0d
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 11585839427
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2000c0310003c0030f0c0d
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 11905839427
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2000c0310003c0030f0c0d
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 11969839427
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2000c0310003c0030f0c0d
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 12033839427
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0d00c80f230f00310000c00f00000d
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 12545839427
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f3c3433130340f23cf3cc030f3f000003c000300031
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 12609839427
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0fcbc0d03c803303c4cfc00c4c3c0003c00f0f0c0d
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 12673839427
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f200cc0310003c0030f0c0d
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 14145839427
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d03c800330f00310000c00f00000d
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 14465839427
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d03c800330f00310000c00f00000d
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 14529839427
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d03c800330f00310000c00f00000d
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 14593839427
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc0d00c80f230f00310000c00f00000d
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 15105839427
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f00c0f300f000000c00f003f00
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f200ccc0d00c43310034f0d
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 15169839427
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfc00c4c3c0000c00f003c3c
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc3f23037c0d03c8033
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 15233839427
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d03c803330f00310000c00f00000d
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 15374639427
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f203380310003c0030f0c31
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 15381039427
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c80ce3034c313cc4f0d3cf3cc030f03000003c00fc00031
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 15384239427
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c80ce30343313cc4f0d00c4c3c3cf3f000003c00f300c31
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 15397039427
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f203f80310003c0030f0c31
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 15400239427
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f203f80310003c0030f0c31
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 15403439427
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c4c0df0340310003c0030f0c31
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15406639427
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33f80f203fbcfe3034c31f0c4c3c0003c0000c7c0d
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 15413039427
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f203f8c0d30c43313cc4f0d
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 15416239427
noncomputable def c1468tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3beb78ddf12afade377c4abea0021f10efaa2377c4abea88ddf10003de377947d5e00010800038002794000000004000778000408000e88dde50efa80087c4
noncomputable def c1468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xabda88de2a4009a2378a9abda00222a400980088a93bda88de2a40002237281000178dca05f57c6f1adc7d5e0446b70077c6f1adc00000008a04ef680088a9
noncomputable def c1468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079157980) c1468tll c1468tlr
noncomputable def c1468trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xabeb78dd4f40000045382abea88dd4f4003de3753d3beb78dd4f6afa800853d000e88dd4f4003800853dabdb78de2a4009de378a93bea00214f4efaa23753d
noncomputable def c1468trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1df1ba9b5df57c6ea6d700011baa67c077810a6d77d5e0429b5c0000111bce00011bc6f38077c6f1bb601de0446ed9f578111bb67d5f1bc6ed8000010a99f
noncomputable def c1468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74339202) c1468trl c1468trr
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028340807849) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178dd11bc6f1022200200010000), (unpackWindows 6 3 5 0x2afa9df57d5e03bc0038000), c1468t⟩
theorem c1468tll_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tll.values = true := by
  decide +kernel
theorem c1468tlr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tlr.values = true := by
  decide +kernel
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079157980) c1468tll c1468tlr (by decide +kernel) c1468tll_closed c1468tlr_closed
theorem c1468trl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468trl.values = true := by
  decide +kernel
theorem c1468trr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468trr.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74339202) c1468trl c1468trr (by decide +kernel) c1468trl_closed c1468trr_closed
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028340807849) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 15419439427
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4c0dfff003130c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff803f33fbcfe03c83f203f83fe
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 16641839427
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3203c80310003c0030f0c0d
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 18305839427
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f30340f2000cc3c00c7c000000c0000f000d
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 18369839427
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2000cc0300c400d0003c0030f0c0d
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 18945839427
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f230cc0fc0003c0030f0031
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 19009839427
noncomputable def c1474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c1474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0dfc340cd03c4c0d3ff3ffc00c7c0d
noncomputable def c1474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1474tll c1474tlr
noncomputable def c1474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf3303c83f20f34fcdff34c33
noncomputable def c1474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3ccff3ffccc3f
noncomputable def c1474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1474trl c1474trr
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474tll_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tll.values = true := by
  decide +kernel
theorem c1474tlr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tlr.values = true := by
  decide +kernel
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1474tll c1474tlr (by decide +kernel) c1474tll_closed c1474tlr_closed
theorem c1474trl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474trl.values = true := by
  decide +kernel
theorem c1474trr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474trr.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1474trl c1474trr (by decide +kernel) c1474trl_closed c1474trr_closed
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 20481839427
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf200fcc0d00c43313c37cc030f3f000003c000300f3c
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 21825839427
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c0d00c7f3c33f0331f0f3cc030f3f000003c000300f3c
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33f0fcbccd03c80cd3c37f0d3334303
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 21889839427
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034031fcf0cfc03c4c3cf0f3f000003c00f300f3c
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0f20fc8ccdfc340cdf334303
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 21953839427
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034031fcf0cfc03c4c3cf0f3f000003c00f300f3c
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0f20fc8ccdfc340cdf334303
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 22017839427
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0d03c4cfc00c4c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc3f20c0fccd0334ccd03c80c3
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 22145839427
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034031fcf0cfc03c4c3cf0f3f000003c00f300f3c
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0f20fc8ccdfc340cdf334303
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 22209839427
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034031fcf0cfc03c4c3cf0f3f000003c00f300f3c
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0f20fc8ccdfc340cdf334303
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 22273839427
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d3034031fcf0cfc03c7c3cf300c3c3c000003003c00fc00f3c
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fc30300ffc3f0fc803203c8ccdfc340cdf334003
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 22337839427
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0d03c4cfc00c4c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc3f2000fccd0334ccd03c8303
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 22465839427
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30340f10034cfc3cf3f3c00c4c3c3303cc03c000003003c00fc03c3c
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f0ccc03ff0fc3f2f3340f2033430d3c37f0d3334033
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 22593839427
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0d03c4cfc00c4c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfccf20fcbccd0334ccd03c8333
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 22657839427
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0d03c4cfc00c4c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc3f20ccfccd0334ccd03c8cf3
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 22785839427
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c0d00c7f3c33f0331f0f3cc030f3f000003c000300f3c
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33f0fcbccd03c80cd3c37f0d3334333
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 22849839427
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034031fcf0cfc03c4c3cf0f3f000003c00f300f3c
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0f20fc8ccdfc340cdf334333
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 22913839427
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034031fcf0cfc03c4c3cf0f3f000003c00f300f3c
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0f20fc8ccdfc340cdf334333
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 22977839427
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303403103c4ffc33f3cfcfff0f3c30f3c3cf300000f003f00ff03f3c
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f0fcc03ff0fc33303c83f23334f0dfc340cdf3340f3
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 23041839427
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30340f230f0000f000031
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 24385839427
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30340f2000cc3c00c7c000000c0000f000d
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 24705839427
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fcf0d00c4c0d03cbcc030f03000003c00fc00f3c
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 24769839427
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fcf0d0cc4c0d03c8c3c3cf3f000003c00f300031
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 24833839427
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8003030c032303430d3c34332
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 25089839427
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f203cc0310003c0030f0c0d
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 25345839427
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c80f330340310cc4f0d30f03c0ff03f000003c00f300f3c
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 25409839427
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f30fc80f300fc0ff
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 25473839427
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340f2fff00313034cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 1310663427
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc030f0f3c0303cc00003c00fc003c0
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f23338fceffc4c3d0cc7f31f3c4f3d
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 2590663427
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031f0c40f1f0f0cfc0003c0030f3cfc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcce0c3cf0f3fcbff2f0f40f20fc8cce
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 3870663427
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f40f233380310003c0030f3c31
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 7710663427
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c7cc00003c00fc03fc0
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38f3df3c7ff130f40f2
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 8990663427
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c7cc00003c00fc03fc0
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38f3df3c7ff130f40f2
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 16670663427
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccce33cbcf2f33bc3df0c4c3df0f0000f000c3c00c40f2
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 20510663427
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4c3c3cf00310303cc00003c00fc03fc0
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c8cce3f38c3dfcc7cf1ffc4f3d
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 21790663427
noncomputable def c1507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cc00003c00fc03fc0
noncomputable def c1507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc7ffc33f3cfc3ff0031
noncomputable def c1507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1507tll c1507tlr
noncomputable def c1507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dffc4c3df0f7f3d
noncomputable def c1507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0fc8ccef33bfce
noncomputable def c1507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1507trl c1507trr
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507tll_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tll.values = true := by
  decide +kernel
theorem c1507tlr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tlr.values = true := by
  decide +kernel
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1507tll c1507tlr (by decide +kernel) c1507tll_closed c1507tlr_closed
theorem c1507trl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507trl.values = true := by
  decide +kernel
theorem c1507trr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507trr.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1507trl c1507trr (by decide +kernel) c1507trl_closed c1507trr_closed
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 23070663427
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c7cc00003c00fc03fc0
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f38f3df3c7ff130f40f2
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1342663427
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3d03c8cfe03f00310003c0030f3c31
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 2622663427
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fd03c8cfe00c7c310003c0030f0c3d
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 7742663427
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ff00c3c3cf3f000003c000c03cc0
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cfe3ff8c3dfcc7cf1ffc4f3d
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 9022663427
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c7cc00003c00fc03fc0
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cfe3ff8c3dfcc7cf1ffc4f3d
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 14142663427
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0f40f2f3fbc31f3f0031f0f0000f000c3c33f0c3d
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 15422663427
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd03cbcfef0f7c3130f4c3c0003c0000c4cfd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 16702663427
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30f40f233f80310003c0030f3c31
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 20542663427
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4c3c3cf0031f3003c00003c00fc03fc0
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe3ff8c3dfcc7cf1ffc4f3d
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 21822663427
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3dfff0031f0c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0fffffd03c83fd33f7cfd3ff43f2
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 23102663427
noncomputable def c1518tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ef2f8bf7133bcbe2fdc4de7717c72f007daeb1cbcde76bac72f0fbc80009accef200026b00798000408000000004037998000100000e000a65007dc5f1cbc
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3796800058901da0001684003d62fddc000e05d7770000000228101f6002f35379d800bcd4cef358bf710fbc8175dc4cef205d7710003be2fddc
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081482608068) c1518tll c1518tlr
noncomputable def c1518trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbcc5f17eecef317c5fb8fbc800bab6cef2002ead8003c5f17ee000117dce080002eb7382cef20009b3400380086cd00000114e08003800bab6
noncomputable def c1518trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7d81758e7de7605d639f79dbe2f8e701f758be39f79dd62f8e7000158bee7c0000175b9f3ef2bac5fbb3bcaeb17ee0000f8bee7c07dbe2f8e7
noncomputable def c1518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988485614) c1518trl c1518trr
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081392244429) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2eabac62f8d62f7c5e002c0010000), (unpackWindows 6 3 5 0x379d80fbcef27de40038000), c1518t⟩
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tll.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlr.values = true := by
  decide +kernel
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081482608068) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518trl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trl.values = true := by
  decide +kernel
theorem c1518trr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trr.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988485614) c1518trl c1518trr (by decide +kernel) c1518trl_closed c1518trr_closed
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081392244429) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 8257879427
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0330f40f2f00cc3c00c7c000000c0000f003d
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 9537879427
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f2300fc0300c403d0003c0030f0c3d
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 21057879427
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 22337879427
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2f00c0310003c0030f0c3d
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 789079427
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0031f300c3c0003c00330033c
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfccef0cccf3fcf40f2f0f433d3cf4cce
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 792279427
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccccefcf40f2f33833d30f7c3d00c4000f000c3cf0c4f3d
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 795479427
noncomputable def c1525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c7f0310f0f0ff000c0f000313cc00fc000cc00f0000000030000f0003f00
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc4f3f13f3c7fcf1fcfc7ff313c3c7f331ff0c4f3313fcc7f0f1
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1525tll c1525tlr
noncomputable def c1525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3c3380f0e00c38330e0fc380c32003c83c3d0c0f40c3d000c80c0e
noncomputable def c1525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f333fccc33330f0ccfc333ccccffce0c0ccf3ce3f33833ce0ff38f033
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1525t⟩
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tll.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlr.values = true := by
  decide +kernel
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trl.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trr.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
