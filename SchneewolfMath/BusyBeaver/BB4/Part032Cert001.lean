import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def c56M : Machine 4 := unpackMachine4 120699467
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c54804000331520101e15662f52ef95598bd400000008806ef90058bd401e00462f50078000040800000000402ef5000010001e00162f52ef90118bd4
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18a90e080000118a9e01e0cc55976ef9331565d00000110e0a577e2acc4901e02c55974003e2acc4195de000b0a40038008c4185df8ab3126ef90b1565d
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299820780585) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85de000142e577800050b7cae0021f88f0be2ac7e27caf8ab1f88f0b80027e27cae0009f88f0bd598abe3c2e0162af9f2b8058abe7caf5662af8f0b80087e2
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2177b31593395decc564ce5778b1593385de8c564ce577a31593385de000148e5778000523000e2c5604c003a315813000ecc5604e1778b15933
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534355) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89754270) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2acc011800b0cc5518a8b15c55800200010000), (unpackWindows 8 3 5 0x7cae785eef900f095df0bbc0038000), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299820780585) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534355) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89754270) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 120707467
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x88040780118bd43ee40462f537b90118bd401e00162f50fb90058bd400000000402ef5000010001e000010237b90058bd4
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c2e0162af8000004438200018a90e080000118a9e01e02c55974fb90b1565d85de000b0a65778002c29000e00231077b90b1565d
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36786689) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x95de000142cf0b80087e2dcae0021f8a177800050bdef78ab3728f0b80027e2000f8ab370807de2acdca3ef78ab372b72b80027e2
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef68c564cf7bd8b1593301f68c564ccfbda31593395de000148c07d8b15933000e2c5604c003a31581385de000148cfbd8b15933
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534355) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791248526014) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x46002c2315162a00200010000), (unpackWindows 12 3 5 0xdef67dec07dee573c2fbdc8fb900f095df0bbc0038000), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36786689) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534355) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791248526014) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 120715467
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e00462f52ef55658bd401e00162f52efd4b15930bbd40162f52ef50118bd4bbf48c564c2efd0b1593001f48c564c0078000040800000000402ef5000010001f42c564c007d4b15930
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85df8acb1a40000044382000f8acb1a6ef54b1565d01e12c55975577e2b2c69bbd42c559761778002c29000e00231040004b1520100000008804000231520155de000b0a40780b1565d
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32302795732) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x55de000142e177800050b7aaf8ac9f89eab80087e23c2e0021f88f0be2b27e27aae0009f89eabd658abe3c2f5962af9eab8058abe00000462a780005658a9e3c2e0162af8f0b80027e2
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x55df2c5552e177cb1554b55de8c5552d5778b1554b85de2c5552e177a31554b85df8ab34ae177800052355df8ab34ac003cb15813000e2c5604c003a31581355de000148c003e2acd43
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534355) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103433090) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2c011800b12c5518a8b15c56400200010000), (unpackWindows 8 3 5 0x3c2ef55c07842ef55df77a80038000), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32302795732) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534355) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103433090) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 120731467
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5a2b4db560d68ad36d5855e000aca400022d32016d5e000aca40038008b4101e0045ab320d68056acc3c1a015ab30078000040800000000402af500001006b5a015ab300000002201
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe8b4e04e15780005236d5e000142e0da80027da3c2a0021f6800380028133c2a015a6f9ada80569be836a015a6f80005a6438201e02b4db5400000443820000045a679ada80027da
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032548333269) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8b005645a600200010000), (unpackWindows 11 3 5 0x78560dab5b501e10abdb579e0d835ad6b40038000), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032548333269) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 120739467
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e4275eb54f2a804eedd01e4275ead655e8002739000e0023d24000000220100008f64804079000040800000000403715000010001e4047b7925b88002f29
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe8f6644e5b880005233caa013afd8f2d80088fa000e000a44c000011ec9e3cb6017b318000004438201e42f65bb64de80027790001ec90e08f26804ebf6
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1041127304933) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x47802f23d9009c00200010000), (unpackWindows 7 3 5 0x796cf2a80f296e279340038000), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1041127304933) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 120747467
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e02d667361778002d2901e02d666d40038008d4101e0046af50000000220100000000402ef5000010001e000010200002355201
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85de000148cf0b80087ea000e000a04c003a3558133c2e016aaf8f06805acd600000110e080006aa43820000046aa78f09805ace6
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32224138973) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8d005a46aa00200010000), (unpackWindows 5 3 5 0x1e1701e10bbc0038000), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32224138973) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 120795467
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e02d55b7407e0b596cd01f88d65b361778002d29000000088040002355201000e0023504078005abd401f82d666d007e23599b401f82d566d00000000100bbd40000400078000040801f88d566d0078011abd4
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfacb79ce1778000523000faab790c0038b5581385de000142c0038002813000e8d5604cf0b80027ea3f26016b398fc9811ace63f26016b3580006aa43820000046aa78f0b805aabe3f26046b358f0b80087ea
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x11a00b48d645aca35516aa00200010000), (unpackWindows 6 3 5 0x7e1e1701e10bbc0038000), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 120643487
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc30400010c004c03c00000c00030cf33001
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc3cc00c30c3cc30c033e30cf8003e000c80332300f83003
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 120675527
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c000403cc0f033c03030c00003000cc00cc0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330c03e300cf030c340320c04f010304332
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 120715527
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300703cccf0001cc030c000030000c00cc0
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3000cc033c0c332030430d00c803e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 120755527
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c3320cf403200f80013004cc00003000c0f00c1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 120795527
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c000403cc0f033c03030c00003000cc00cc0
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330c03e300cf030cf40320c04f010304332
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 120643547
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01ccf000130070c00003000cc0303c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc033c0c03e33040320cc833e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 7800643567
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc13004f01cff0f3cc3f000130f33c0c0f33000003000c30333c
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccc33f0ff0f300c03e03f8cf200c83323fc8f03
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 11640643567
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0300f8003330c33203040320004000c00303c3004cf2
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 20600643567
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04ffc0004c01c3f0cfc0003000c0f33fc
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccc33f0fc3f00f83fe0cc8cf23fc8c03
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 24440643567
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33233c80c10004c0100cb0fc0ff303c000300003f33fc
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3c33f0cc033fc803e330fc3f
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 120643587
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0320cc803e0004c010003000c0f00c1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1403843207
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c803e300cc0100030000004032
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 2683851207
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc830013c004c00df0000000100003000030000c001
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c00cf0030c03c303e003c803f2000f800fe
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 2683859207
noncomputable def c76tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3400dc0340cdc004c0100030000007c01
noncomputable def c76tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2f0c80f200cb03230cb0f2
noncomputable def c76tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c76tll c76tlr
noncomputable def c76trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfe30fbc3effc803ec0f80fe
noncomputable def c76trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c76tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c76trl c76trr
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tll_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tll.values = true := by
  decide +kernel
theorem c76tlr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tlr.values = true := by
  decide +kernel
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c76tll c76tlr (by decide +kernel) c76tll_closed c76tlr_closed
theorem c76trl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76trl.values = true := by
  decide +kernel
theorem c76trr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76trr.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c76trl c76trr (by decide +kernel) c76trl_closed c76trr_closed
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2683867207
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00dc3373cdc004c0100030000007c01
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c03f00fc0f
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 2683875207
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdc0340cdc334c01f0040010003000c00400d
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f2c0c8c32f0c8cf2
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbcfe0ffb3fe03fb0fec0f8c3ef0f8cfe
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf303fc0f300fc03003c0cf
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2683891207
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003430013c004000d0c000000100000c000f0000c001
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c30033c00c300f000f8303e0c0c800f200fc800fe
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 2683899207
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c004f00130034000100000c000f0000c001
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c00cf0030c03c303e003c803f2000f800fe
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2683907207
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c004f00130034000100000c000f0000c001
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c00cf0030c03c303e003c803f2000f800fe
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 2683915207
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c004f00130034000100000c000f0000c001
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c00cf0030c03c303e003c803f2000f800fe
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 2683931207
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc830013c004c03dcc000000100000c000f0000c001
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c00cf0030c03c303e003c803f2000f800fe
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 2683939207
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f703d30f7c3dc004c0100030000007c01
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc3203cb0f200cb032cff4ffdfff4c32
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fe00fb03ecfc8ff2ffc8c3e
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf300fc03cff8ffefff8c0f
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2683947207
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03dc3f73fdc004c0100030000007c01
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c03f00fc0f
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 2683955207
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03dc3f73fdc004c0100030000007c01
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c03f00fc0f
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 2683971207
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3300ccc030303c0c00c303cc0030c03c00000000c00033003c300
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc04f3013f004030130c04f00133004c0010f30000010c0043c01
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f80c3e003c803f2000f83032030c8c33d330f4033d000c83c32
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf3030c03c3c0f0f00cfc03003f830033c00c3303
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 2683987207
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c01c0f700100030000004c01
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fc80f200c8c32f0c8cf2
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe00f8c3ef0f8cfe
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 3963843207
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f004032c0cb00100030000004c01
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 5243843207
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8032c0c8c32c004c0100030000007c01
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f803ec0f8c3ecfc8ff233cbcf20fcbff2
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03003c003c00cc03cff8ffe33fbcfe0ffbffe
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 7803843247
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c030004c0100030000030032
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 7803843287
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200f80030004c0100030000030032
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 7803843327
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c030004c0100030000030032
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 7803843347
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c030004c0100030000030032
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 7803843387
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200f80030004c0100030000030032
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 7803843527
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300403c00040c00003000cc030c0
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c03e3c0403203c8c03
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 7803843547
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01030733c0004c01c30003c0003000cc0303c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cf03330cc0f00f833e00c833203c8c03
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 7803843587
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303c0f200f8c030004c01000300000f0032
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 9083851207
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300400d00030000004032
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 9083859207
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300400d00030000004032
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 9083867207
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300400d00030000004032
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 9083875207
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200f8003300400d00030000004032
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 9083891207
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300400d00030000004032
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 9083899207
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300400d00030000004032
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 9083907207
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300400d00030000004032
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 9083915207
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200f8003300400d00030000004032
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 9083947207
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f4c0100030000007c01
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbc32fcf403230c80f2
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbc3effc803e30f80fe
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 9083955207
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c03300403d00030000004032
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 9083971207
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0400130040c00003000cc030c0
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c03e00f403203c8c03
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 11643843207
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03e000cc033004032000300000040f2
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 14203851207
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e0004c010003000f000c0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 14203867207
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32300c8f00d0c037300dfc03400010c004f00000000c000fc0033001
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ff3003f00f830030c0fff0f2000fb30f2003c830f23c3c8c03e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 14203899207
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00c80f200f8c010037c0000030000004c0d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 14203907207
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e0004c010003000f000c0d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 14203915207
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f300c03f00f803203c800300340013004c000003000f000c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 14203931207
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e0004c010003000f000c3d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 15483851207
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc30030c0fc303e00fc8003e003f800323c004f00d00004000030003c0000c00400f2
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 15483859207
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33400dc037c0dc004c0100030000007c01
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc3203cb0f200cb0320f373cdff34c32
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fe00fb03ecfc8ff2ffc8c3e
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff300fc03cff8ffefff8c3f
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15483867207
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0df337fcdc004c0100030000007c01
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff8c03f00fc3f
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15483875207
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf034ccdf334c01f0040010003000c004c0d
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f2c0c8c32f0c8cf2
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbcfe0ffb3fe03fb0fec0f8c3ef0f8cfe
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ff30ffc3f300fc03c0ff0ff
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 15483899207
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034c0100030000007c01
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0330fcc3e03c83f200f80fe
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 15483931207
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc30030c0fc303e00fc8003e003f800323c004f03d00004000030003f0000c00400f2
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 15483947207
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200fbc32fff403203cbc01f0f400100030003007cfd
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff300fc0330fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 15483955207
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0fc803203c803ef3f7c01f0f400100030003007ffd
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe300c3fe33fbcfe3ffbc03
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 16763843207
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbc3203c83f23007c0100030000004032
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc03f00cc3f0ff8ffe03f8cfef3fbffe
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 18043843207
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc803e30fbc0100c8001000300030040f2
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc03f00cffef3f83fefff8c3f
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 20603843287
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301033000130040c00003000cc030c0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcc0300c80f200f8f03
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 20603843327
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fc03e00c80f2300cc010330001cc00000c000300c300f01
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 20603843347
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fc03e00c80f2300c3010004c01c300000c0033000330f01
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 20603843387
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301033000130040c00003000cc030c0
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcc0300c80f200f8303
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 20603843527
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01cf000fc00070c00003000cc003c0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fc03e3c0403203c8c03
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 20603843547
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc013c073fc03f30fc00073c0c0f33000003000c30333c
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccc3300cf033f0c0f200f80320f04fc10cc833e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 20603843587
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fc0f200f8c030004c01000300003f0032
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 21883859207
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e300400d000300000040cd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 21883891207
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fc03e00c80f2300cf010004c01cc00000c000300c3000cd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 21883899207
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fc03e00c80f2300cf013004301c300000c00330000040cd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 21883915207
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010004c010c040c00003000cc030c0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcc0300c80f200f8303
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 21883971207
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301cf0000130070c00003000cc003c0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fc03e03f403203c8c03
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 24443843327
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010330001300730000030000c030c0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0303c803e300c3c3
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 24443843527
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30040fc0ff0001c3003c00003000cc033c0
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f00f8c033c0403203c8f03
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 127043227
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c00100030000030c01
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 127043247
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c00100030000030c01
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 127043267
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c00100030000030c01
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 127043287
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03e000cc030004c0100030000030032
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 127043327
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c00100030000030c01
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 127043347
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c00100030000030c01
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 127043367
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c00100030000030c01
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 127043387
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03e000cc030004c0100030000030032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 127051427
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00d00c803e00f000100030003000c01
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 127059427
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00d00c803e00f000100030003000c01
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 127067427
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00d00c803e00f000100030003000c01
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 127075427
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c803e000c0013004c00000300000f000d
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 127091427
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00d00c803e00f000100030003000c01
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 127099427
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00d00c803e00f000100030003000c01
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 127107427
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00d00c803e00f000100030003000c01
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 127115427
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c803e000c0013004c00000300000f000d
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 127131427
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 127139427
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 127155427
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 127171427
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30c0330003ccc00f00000300030000c0
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03e300cf0300f433d30043013c04032
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 127179427
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc100004300100cf0003c300f0c33c0f30030c0cc300300000000c000cc0033cc0
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30c30c0cc30c00c003e00cf800c3000c8033d30cf4003d033043cc1300f40332
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 127195427
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 127043447
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c001000300000f0c01
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 7807043467
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d5cad4945e3aaf34c4003800ad49000157608040796aae560000000088051788002d310010056af52f160b55e38bc59cd578e0079000050800000000402f1600001000001aabb080004395abd4
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x102d55d7c004735575f45e200018ac0038002913000f576244d178eaae62b022f572a3a808bd79aac6022e002a3a8000395aa9e0000ec10e08000015aa9e022e016ab180002b55403
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6abcaf34e5680ad005aabb1cd545aaeaaeab9400280010000), (unpackWindows 5 3 5 0x11745e200200038000), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 9087043467
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f00c3c30303c0c0000f3cc0030c03c00000000c00033003c300
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc04003200c043301ccc043c01cf00730010000430013c004fc01
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248892) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fbcc3ef00f8303ecc0f83332cccc83c32cc0c80c32cf0c8003e
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff033cf3030030cf0c30f00cfc03cf0f830033c00c3303
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248892) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 127043487
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c001000300000f0c01
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 127043527
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0c0320c04f0100f800100f033c0300000c003300c300c01
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 127043547
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300433cccf0001c30003c0003000cc0303c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc033c0c0c30cc803e0304cc100c833e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 7807043567
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303c0f200f8c030004c01000300000f0032
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 20607043567
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcc030fc803e030c0320004c0103f0000c00003c0ff00f2
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 127043587
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c001000300000f0c01
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 4226387427
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d000c80001000f4c03d000f0c03c000003000cc003c03c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30030c03cf00f3c3cbf0f2f00c800f20c3c83003
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 5506387427
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1723843447
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c030004c01000300000f0032
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1672643567
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c030004c01000300000f0032
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1679043567
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200380030004c01000300000f0032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1685443567
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c030004c01000300000f0032
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1688643567
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c030004c01000300000f0032
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1695043567
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f200380030004c01000300000f0032
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1704643567
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c030004c01000300000f0032
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1717443567
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300403c00040c00003000cc030c0
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c03e3c0403203c8c03
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1720643567
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010cf000130070c00003000cc0003c
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3c0ccc3303c03e00c833203c8c03
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1727043567
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300403c000730000030000c030c0
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0c3303cc0300c80f200f8f03
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 2965443567
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb001cc070c130f0f3c000030000f0001
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ff03f30cc0f300fc033cc80f20338f03
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 2968643567
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8301cc070c13cf0001000003c30f3001
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ff03f30cc0f300fc033cc80f20338f03
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 2971843567
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cb001cc070c10cf0f3c000003c30f0001
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ff03330fcc3300fc033cc80f20338f03
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 2975043567
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb301c3040323cf0001000003c30f3001
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ff03f30cc0ff00c30303c80ce300cf03
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 2997443567
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf040320c07301c304f3c000403c00003c030f3001
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ff03f30ffc3300fc033cc80f203f8f03
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 3000643567
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c83c1cc070c1cf04f3c0004c3c000003c0cf3001
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cfc3330fcc3ff0fc033c0c0fe3cc80f2300ff03
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 3007043567
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32cc070c1cf04f3c000403c000030030f3001
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcc30f0ffc3f00cf0303c80fe300ff03
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 4226243567
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c80032300cbc03c00000003c300f00001
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c300f3c03c30030c3c8f0f2fc3cb3003
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 5506251567
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 5506259567
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 5506267567
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 5506275567
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f003000400d0000c0000f0032
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 5506291567
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 5506299567
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 5506307567
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 5506315567
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f003000400d0000c0000f0032
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 5506331567
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 5506355567
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 5506371567
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c040c00000c003c0003c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303f30303cb003300cf03
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 5506379567
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200040c100f403c0000c003c0033c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f30303cb003300cf03
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 5506387567
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 5506395567
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc800100f4f000000c000c0003c
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303cf03c00cc03cc0c0c3
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14466267567
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d000c800010c034f00d000f0c03c00000f000fc003c03c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0ff30030c0fcf03f3c3cbf0f2f00c800f20c3c83003
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14466275567
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc00300c80f2c00c0010037c000000c0000f0c0d
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14466291567
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80f2300c0010003c0000f0c0d
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 14466299567
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c8c03000400d0003c0000f0c0d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 14466315567
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc00300c80f2300c0010037c000000c0000f0c0d
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 14466379567
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f433c00043c1f303fc00003c00fc0003c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f03c8c0303f40320cc8f03
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 15765443567
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c0e300fc01000003c0004032
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 15771843567
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e3038c03f004032000003c00040f2
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15775043567
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0030038c0e300fc0100c8001000003c30040f2
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 17045443567
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3203c8032fcf0001f0cbc3c0cf003c000030030f0f3c
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0ffc033c0fcce0338cce300ff03
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 17055043567
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbf3200cbc3203c8f3cfcf0c3c000003cf0f0001
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff30cc3f0cfc3033c0cc03333bccef00ff03
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part032
