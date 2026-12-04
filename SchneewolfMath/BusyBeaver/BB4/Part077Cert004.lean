import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c294M : Machine 4 := unpackMachine4 21726751207
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xefab14540003eac81d0000fab0a040038002515000efa89454ea4800028100000008a04003d9f56280000000040000049f5100000167d59000003ea2281
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7549f548a01d567d5228000544538200015614e08075000048a3a936b3f154104dacfc550412593f154ea4cacfc5504132b3f1540000045382
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006253702229) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x52716b5acfa09c5ad6b3e8270595acf949c4ad6b3e82712b5acf949c00b2b3e827002cacf807559f54b201d527d52c800849f54b2002167d52c949c1656b3e
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xea4dad67e304136b59f8c10496567e33a932b59f8c104cad67e300216b3ea9c00380b27ab01d52b3ea9c0084acfaa701d56b3ea9cea496567e3
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23394975) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31406971174) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d6b4ad62cad67d64fa80b2b59f2b3cb27beac000afa880010000), (unpackWindows 6 3 5 0x800ea041275240038000), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006253702229) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23394975) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31406971174) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1061151287
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34c313037c0d30300310000cc0f303031
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf203fb0fe03cb0f23c37f0dc0c8cf2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 7717151387
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cc0fe0003c00f2000c8c032003f8000d0c0c73031cc03000000c000300c000c4300d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 20517151387
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe300fc030d300c800f2000c730310000030c0cc030300d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 7717151587
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfc0cff330fccfcf030fc0f3f3303ccf0f00f000000033000fc03333c
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c73cf1cfcc430f1cc3c40c31cf0c400310fff33ffccc0c73331
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8cf32330c8033230cc80c0d0f0373ff1ccfc43ff10c034c032
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3333c03cf30f3c0ffe33ff803fe303f8ccfe30ff8c0cf
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 20517151587
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82fd27f65a2cbf01fd968d2fc07f65a000049fd95805b2fec9f53dacbfb27d482fc07f65a17e6c9fd448000f27f65017e681fd448f6b20001e5000000001005f9a0000400f0c8000794000e07f6500f0cbfb27d4
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x596003fdd74bf3fa8d353c16003fdd60bf3fa8d35b2fc000b4d74bf0002d35b2fcfea34d40003fb2b1d000e000a054003bfb281500000008a074bf49fd9683c160000a07da580002810000fec8a060bf0002d35
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3075005733224) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2dd9572b97ed0005cae01e1d9572b97ed49fd5a25fb400016297ed01fd5a201e000172b80007645382f696fecabe400000453823c16fecabe4f05f64ff750597d93fdd7da5f64ff750596fecabe4078000058a
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17ed764fee701e1d93fb9c00b764fee701e0003fb9c07849fd5ca002d27f57297ed000fee701e007f572acbf3fb26bed2fcfec9afb4bf00006be82fc0001afacbf00006be82fcfec9af800b01fd5ca
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1644291251374) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4236314214261) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127f40febfb2ec9e003c0010000), (unpackWindows 11 3 5 0x1a5facbf417e5fb400580787b4b0596782c0038000), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3075005733224) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1644291251374) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4236314214261) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 6190751207
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc34c0df03430d00c70310000cc0f300c31
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3fb033c3c8cf2fc3703203cbcf2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 7726751527
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fecc03c030d300c800f2000c730310000030c0300f0300d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 20526751287
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0c037300d0ccc7303100cc7333133330c0cc033300cc000000c0c0333000031
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f00cff003fcc0ff033f033f8ccf2303f8c0f2300c800f2033c8ccfe
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 20526751327
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33031030c4cfcc30f300fcc000c4c0cc333300f000000033000fc0003cc
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0340c0dccfc43ff1cffc43cf1cf3c430f1cccc73f31cc3c433f1
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff80ffe303f8ccfe00ff80f3233cc80332300c8cc3230cc800f2
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcf3fc33ffccffc30ffcc3ff333fcc0ff3c3fcfcfc3cff
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 20526751347
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034330d0ccc733310c0340031cc0c40ccc00000c0cc333300331
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc0cfe333fb303f033c8ccf2300c800f2303c8c0fe
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 20526751547
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff343ff10cfc40ff10c034cffc000c4c3fc00000c0fc03ff33031
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc0ffe33ff8c0fe003c80ff230ffb303f
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 53151207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f8c0fe003c830cd300c803f200c3730310c03433c00000030c0000c40f0d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 126751227
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c313037c0dc330031000000c0333031
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fec3c8cf2f3cb0fe
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 126751247
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d3037c0d00c703100000ccc330c31
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3f3c80fe03cb0f233cb0fe
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 126751267
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f23037c0d00c8031c0c40cc000000cc330c31
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0c30f0f3c303fb0fe33cbcf200f80c3
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 126751327
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3003cc30f300fcc0fc00c0cc00000330003c00cccc
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc730f10f3c73cf1cccc73f31cc0c40c31cf0c430f1
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc8cc3200cc8c332030343c0d0ffc73ff10c034c032
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0ccffe0cf0c0fc300ff8c3fe003c8c0fe333f80ffe
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 126751347
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc037300d00cc43331cccc4cccc000c4c0cc0000000cc033333031
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c3033f8ccfe00f0c0cf2333c800f2ccc34c032303c8c0fe
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 126751387
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03733310c0340331000c730310ccc40ccc00330c0cc03300000000300c0c033300cccc
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c300f0c33c30cc0cccfe00c0f3303303f80cf2333c800f2ccc34c032303c80cfe
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 126751427
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03703130c4c0d03f30fc0003c0030f0031
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3f3c80fe03cb0f233cb0fe
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 126751447
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303230c4c0df03403100000fcc3f3031
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fec3c8cf2f3cb0fe
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 126751527
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d000c730310c034c03c0000030c00cf00c0fc
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0fe0c30c03f20c334c032003c8c03e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 126751547
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4300dcc0c433f103fc40ffc33ff003fc00000c0fc30ff00031
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c0ffe33ff833c303fc8c0fe0ff34c032003c8c3fe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 126751567
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f337c0d333703230c4031c0c40fc000303cc3f0c0d
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0ccc3f30f3c303fbff2c0fb3f2f3c83f23fcb0fe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 126751587
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303230c4c0df03403100000fcc3f3031
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fec3c8cf2f3cb0fe
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 190751207
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203370cd00c800d3037031000003130c7c0d
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0c30f0f3c303fb0fe33cbcf200f80c3
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 254751207
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc0dc0c8c310000031c0c4c0d
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fe33cbcf203f83c3
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 7998751207
noncomputable def c321tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc40c31cf0c733310fc00003100000330003c033031
noncomputable def c321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0373ff10c0340c0d0cfc733f1cc3c43cf1cf3c43ff1
noncomputable def c321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c321tll c321tlr
noncomputable def c321trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8c0fe333f803fe03cc8cf32330c8033230cc800f2
noncomputable def c321trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf0ff0cc0cf33ff833c303f0ccccf
noncomputable def c321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c321trl c321trr
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c321t⟩
theorem c321tll_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tll.values = true := by
  decide +kernel
theorem c321tlr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tlr.values = true := by
  decide +kernel
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c321tll c321tlr (by decide +kernel) c321tll_closed c321tlr_closed
theorem c321trl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321trl.values = true := by
  decide +kernel
theorem c321trr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321trr.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c321trl c321trr (by decide +kernel) c321trl_closed c321trr_closed
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 20798751207
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c034030d03c3400310000030c00cf033031
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc33c3300fcc0fe003c803f2300f830c3
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 446751227
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b2802df5213838000281002802df520eca000fd488b28003f520eca00b7d483c585bca89231601f2a2401d85bca89007601f2a240000000040000016f2a1c3c5807ca89231616f2a24
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c5807e974400016fa5d101d807e974631896fa62d8b1200030f4f1601fa5d101e25be98b631881fa62d000e5be98b407881fa62d00000008a0400380026153c6207e98b4f1896fa62d
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014820242049) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e2fd2e2c8f18bf4b8b201d80016e9989c000079662700016e78003bf4b8b200017d2ce0989c000038200000114e08ec48005c5d3c585be974631616fa5d18b120017174076000048a
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1202de58e2c480b79633b12003e58e31600b74ea000e02de4ce2c4800f96301d802dd3a8f16000f4ea8c58003d3a8f18df4b8b2000f7d2e2c8078df4b8b28c637d2e2c8f1600b74ea
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411824724146) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31699477969) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5be80fd00b7001e00140010000), (unpackWindows 11 3 5 0xc4e23189e3101e318b0f1600ec8b1276240038000), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014820242049) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411824724146) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31699477969) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 446751247
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f833c3300c800f203fc803f10c0340031000000f0ccc0c433cd
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 446751267
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c33c3300f800f200fc8c0fe0c33730310c0340f0c00000030c000c4c032
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 446751287
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff10c0373c31cfcc733f1000c73031000000f0003c300c31
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0ccffe00f0c33c3003c8c0fe300c8cc3233cc8ccfe
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 446751327
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0373f31ccfc73ff1000c73031000000c0003c333c31
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3333f8cffe0cf0c00f2300c8cc3233cc8c0fe
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 446751347
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0373f31ccfc73ff1cc0c40c31000000f0c000c73c31
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3333f8cffe0cf0c00f2300c8cc3233cc8c0fe
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 446751367
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4300d0fcc73f31ccfc73031030c40f0c000000f00000c73c31
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c3fc3333f8cffe00f0c00f2303f8cc32300c80c3233cc80cfe
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 446751387
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03733f1cffc4300dcc0c73c31000000f0c000c73f31
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc333ff80c030cf0cc0fe330c8cf32003c8ccfe
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 446751427
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d000c730310c034033c0000030c00cf000f3c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0fe0c30c03f20c334c032003c8c03e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 446751447
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc73ff1cfcc433f1ccfc73031030c40f3c000000f00000c73c31
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c3fc303ff8cffe0cf0c00f2303f8cc320f034c03233cc8ccfe
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 446751467
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0323c337f0cd0c0340031cc0c7f00d3fcf00f3c0fcf0f33c00000333cfccf3ff3c
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0ff3c3fc30fc0fe3c30c33c3f00f8f3f2fcfcbf0f2003c8f0f20cfc8c0fe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 446751487
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3300c800f2303fb3031000000f3c000c4300d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 446751527
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18951732af4b2545ccabd189501f2af4659399560a2d64e655828b25407cabd1964be55828b592f9560a00001732a9c0000000040000066551003b12f9560a0ec4e655828
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b1207c955596481f255565ad2ac2c96d6b4ab0b254aba00034f4003caa261501d92ac2c940004aa22813b120000a040000002281000e0009854ecb4ab0b25
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4098338325121) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15dd0005c9e01d80017298076665548a01d800012280763e5548a57740001e595dd000038200000114e0ad6497325553b125cc955596497325554aba00175940005445382
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4aba003e5ad2ae80b996b625402e7b2ac9500b9eca000e02e64ced6b66554c26254003fb28ecb66554c265acf95530ad6b3e554c265ad995530ac95000feca
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016630432962) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3119356257621) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x5ce6557caa5cc80f9000f000b2a880010000), (unpackWindows 13 3 5 0x255d57756b5996b1d9601d964a98955ac9659276240038000), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4098338325121) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016630432962) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3119356257621) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 446751547
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd033c4300d0c334003100000033c03cf33031
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3303f830c30f30cc33e003c803f2300f8cf3e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 446751567
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec4800028100000008a04f1516f2aec8c545bcabb378380002813c5407cabb231501f2aec0000000040000016f2a9c01d407cabb007516f2aec
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ad8005c5d56f00000e08f1896f25558c625bc9554ead8005c5d8c6207c955400396f25558ab600030f407881f25553c6207c955407896f2555
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533845) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3de558aa01e379562a8078be558aa3c62f9562aa318be558aa56f00016e780760005ba600017954e08076000048a56f00001e58003be558aa
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xead80b79638ab602de58c00380b79333ab6003e58e2ad800f96301d402df728f1500b7dca8c6379562a8f15000fdca8c54003f72a31500b7dca
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037467736234) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x2dcb7901f2001e00140010000), (unpackWindows 12 3 5 0x8ab6756d5bc46313c6203c4076462a3c5403a80038000), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533845) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037467736234) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 446751587
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f1cffc730f1cccc73f31cf3c73031030c40f3c000000300000c73c31
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0ccffe333f8c3fe0330ccf32003c8cc320f034c03230cc8c0fe
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 510751207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c33c3300f800f200fc8c0fe0c334030d03c3730310000000310c034c032
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 574751207
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cfc43ff10c03430f1000000031cc0c43cf1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc303ff80cc30cf0cc0fe03cc800f203cf803fe
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 1918751207
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a920016d3407501b8dd17a920002cd40000002281000e0009454ea48005b4d4d8e0000a04eaa00b3c407aa802cf101eaa000dc4000000000400eaa000dc40002802cf100ea48000281
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x526c0000e0800000453823bde59e15b4003967856d01de59e15b5ef7967856d3bde06e15b5ef51678dd101de06e15b40751678dd17bd406e37440001678dd13bd459e3745ef781b856d
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027841166801) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd40035389ef5000d4e23bdf3c6dea8003cf1b7aa01df3c6dea9ef7cf1b7aa3bdedc6dea8003b71b7aa01dedc6dea949b000599e01d4000122949b000069601d40016699ef7b71b7aa
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3a9202ce16dea480b385b3a92003616def51670a27000e02ce0adea4800d85b01d459c289cef501b0a277bd406c289c0001670a1f3bd402cd389ef500b34e201d406c289cef51670a27
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31407682786) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82948994) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x59e00dc00b3001a00140010000), (unpackWindows 11 3 5 0xa4d9ef79def01def7a8ef500ea7a9275240038000), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027841166801) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31407682786) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82948994) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 8318751207
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03733f1cffc4300dcc0c73c31000000c00000c73f31
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f33ff833c30ff0cc0fe330c8cf32003c8ccfe
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 14718751207
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff13cc4cf1c0c7fc000c4c31f303f003303c000000c003c00fc0
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2ccc80f2c0c8fcd00c8332fc3730d3c37c0dc034c0d0c34ccd
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303f00c303c00f3fe000cc03c3fb33e03fb3f2f3c83f2c0f83fe
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33fff0f3c33f0fcc3fc0ccc30f0c03f
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 21118751207
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x42e2281000e0009454ea480002819493585ddc3783800028100000008a06524b6177703a93585ddc0ea4b6177700000000040000056171005492d85ddc1524d617770
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54925ac397652496b0e5d549206c397652481b0e5d3a925ac39753cd8000c354f36001715552942ee92501d50bba494ea942ee92594a50bba494ea481b0e5d
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009657109) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xea956174ba54a5585d2e952936174ba01d40016a98ea936174ba94a4d85d2e8075561748ae6f00001a58075000048a00000114e080005c4538201d4d85d22b9bc0005a9e
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x52785ac2fbe49e16b0bef4f3602d618d49e01b0bef927806c2fbc00016b0b9f000e02d60ad49e00b5dc25278003770a49e000ddc2927802d77093cd800d863
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553716765882) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3967476040578) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0bb617016a5ac00d8000d000b0b880010000), (unpackWindows 13 3 5 0x493c52789e6f9bc4a5254a475480754a49549275240038000), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009657109) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553716765882) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3967476040578) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 766751227
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c313037c0df330031000300c3333031
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fec3c8cf2f3cb0fe
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 766751247
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d00c70310000cccf330c31
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f3c80fe03cb0f233cb0fe
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 766751267
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8c313037c0df3300310003c0c3333031
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303fb0fe33cbcf2c0f8cf3
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 766751327
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1cfcc730f1cf0c40031cc0c733313cf30f0cc3f330330c000000c0c0fc30ffcc
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff330ff8c0fe333f8cffe33cc8cc3230cc83c0dcffc4300d300c800f2
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 766751347
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c34c0df03430d00c70310000cccf330c31
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0fe0fcf3f333cbcf2c0c80f2c3c80fe
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 766751427
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03703130c4c0d33f3cfc0003c00f0f0031
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f3c80fe03cb0f233cb0fe
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 766751447
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303230c4c0df0340310000cfcf3f3031
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fec3c8cf2f3cb0fe
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
