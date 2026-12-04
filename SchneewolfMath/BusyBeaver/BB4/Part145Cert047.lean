import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3778M : Machine 4 := unpackMachine4 1097116477
noncomputable def c3778tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23188073d642c62005f592318800dd64016203b7590b188073d64000a77cf49000280077a8000000006035428000180000a0001430b18800dd64
noncomputable def c3778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c6206e63a63aa0000b9d2ea8001daf405881b98e98ea80001a363aa00039958ea80000a0400000032810000f9a4a0400000ef995
noncomputable def c3778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758452068) c3778tll c3778tlr
noncomputable def c3778trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c74001e8da31882f98e901540000e0a31d0000a368c6239e63a405882f98e9000a76e63a40588e798e92c6239e63a4b1882f98e9
noncomputable def c3778trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c74005f34cb1d0073cd38c7401cf34cb1d0017cd32c74003734e31d000dcd3017403be93a31d0000a5e000077cd20c05d00edcd3
noncomputable def c3778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412966328910) c3778trl c3778trr
noncomputable def c3778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411760163049) c3778tl c3778tr
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x173be601cc07780ed001a001c0018000), (unpackWindows 9 3 5 0x463a2c7402ea3aa46312c6202c40028000), c3778t⟩
theorem c3778tll_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778tll.values = true := by
  decide +kernel
theorem c3778tlr_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778tlr.values = true := by
  decide +kernel
theorem c3778tl_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758452068) c3778tll c3778tlr (by decide +kernel) c3778tll_closed c3778tlr_closed
theorem c3778trl_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778trl.values = true := by
  decide +kernel
theorem c3778trr_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778trr.values = true := by
  decide +kernel
theorem c3778tr_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412966328910) c3778trl c3778trr (by decide +kernel) c3778trl_closed c3778trr_closed
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 2) c3778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411760163049) c3778tl c3778tr (by decide +kernel) c3778tl_closed c3778tr_closed
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 1100316477
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef9950000000ca040003e69281a6e2001d5923188007564dc62001d59394d8007564a6d4001f3623150007cd8dc54001f3600029df3e2400000000600002800050c000a001dea39460007cd8
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1df34832f28001d8f805e00efa4ea6d40002c7a3150000b1edc540002c7b9460000b1edaac0000e0805500003828aac0000e0b94d80f98a9dc6203e62a69b880f98a92f2803e76c68cb0000382
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411759376553) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3be603bc0038000), (unpackWindows 12 3 5 0x179ca6cbca5371dc6318c7946536adc5518a80028000), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 2) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 2) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 2) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411759376553) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 1109916477
noncomputable def c3780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c3780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30ec33b3cec3cb3f20ff7032cccb00e
noncomputable def c3780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3780tl c3780tr
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3780t⟩
theorem c3780tl_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tl.values = true := by
  decide +kernel
theorem c3780tr_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tr.values = true := by
  decide +kernel
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3780tl c3780tr (by decide +kernel) c3780tl_closed c3780tr_closed
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 1116316477
noncomputable def c3781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd00c80f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c3781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383f30c3b30ec33b3f20038f3230cb332c3cb00e
noncomputable def c3781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3781tl c3781tr
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3781t⟩
theorem c3781tl_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tl.values = true := by
  decide +kernel
theorem c3781tr_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tr.values = true := by
  decide +kernel
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3781tl c3781tr (by decide +kernel) c3781tl_closed c3781tr_closed
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 1119516477
noncomputable def c3782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4fcc03c43f13030f0c00c0cf03fc0ccc
noncomputable def c3782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce30ccf33c03b30ecccb0f2cfcb0ce
noncomputable def c3782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3782tl c3782tr
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3782t⟩
theorem c3782tl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tl.values = true := by
  decide +kernel
theorem c3782tr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tr.values = true := by
  decide +kernel
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3782tl c3782tr (by decide +kernel) c3782tl_closed c3782tr_closed
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 1125916477
noncomputable def c3783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c0fdcff3333cc0ff3000f1cc330300ccc03030f0000c33030cc3c033cc
noncomputable def c3783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f333ff833f303fccc03e303f8cffd30ff40ffd300c8c3fe
noncomputable def c3783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3783tl c3783tr
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3783t⟩
theorem c3783tl_closed : every (GhostNGram.checkLocal c3783M c3783S 2) c3783tl.values = true := by
  decide +kernel
theorem c3783tr_closed : every (GhostNGram.checkLocal c3783M c3783S 2) c3783tr.values = true := by
  decide +kernel
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 2) c3783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3783tl c3783tr (by decide +kernel) c3783tl_closed c3783tr_closed
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 1132316477
noncomputable def c3784tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e29281000003be255b6b0007b54b5ac001ed500000003281000a001dea31368007b5400000000600002800050c000a77c70926db0007b54
noncomputable def c3784tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x77c520ed6b0000a9e2e26001daf805c00ef9c6c4da0002a7a6db0000a9e9b6a0000e09b6a8000382b5aa0000e09b6b0000a9e
noncomputable def c3784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3784tl c3784tr
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3be203bc0038000), (unpackWindows 8 3 5 0x1716b59b6b4db62e2789b40028000), c3784t⟩
theorem c3784tl_closed : every (GhostNGram.checkLocal c3784M c3784S 2) c3784tl.values = true := by
  decide +kernel
theorem c3784tr_closed : every (GhostNGram.checkLocal c3784M c3784S 2) c3784tr.values = true := by
  decide +kernel
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 2) c3784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3784tl c3784tr (by decide +kernel) c3784tl_closed c3784tr_closed
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 1141916477
noncomputable def c3785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c0f83fdc0cb0fe03c4ccc3f30ff000c0cf030303f1
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3785t⟩
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  decide +kernel
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 1148316477
noncomputable def c3786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c3786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3786tl c3786tr
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3786t⟩
theorem c3786tl_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786tl.values = true := by
  decide +kernel
theorem c3786tr_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786tr.values = true := by
  decide +kernel
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3786tl c3786tr (by decide +kernel) c3786tl_closed c3786tr_closed
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 1151516477
noncomputable def c3787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f3c3fb032c0fb3fe0fc4fcc03c4c0c00c0cf033303fd
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3787t⟩
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  decide +kernel
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 1157916477
noncomputable def c3788tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001daa0002c52750c2aac76c7890002800050c000000006028ab00001800001149c6028ac800050c
noncomputable def c3788tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcab317ed4d0aacc5fb534a2b317ed4d2dca0007534a2b2001daa32ac80076a89728001d4d000cc5fb534
noncomputable def c3788tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733499913896) c3788tlll c3788tllr
noncomputable def c3788tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcaa517edbc0aa945fb6f0a2a517edbc32ab1db1e3c2aa476c78f28a91db1e3ccaa476c78f000945fb6f0
noncomputable def c3788tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x654fdb73240553f6dcc9e514fdb732400000ed895caad17edbc000000032810000938ca040003f6dcc9
noncomputable def c3788tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733170611952) c3788tlrl c3788tlrr
noncomputable def c3788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447056444) c3788tll c3788tlr
noncomputable def c3788trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x565403b639794500ed8e5065403b63955953f6dcd9e514000f3640553f6dcd90654fdb736405500ed8e5
noncomputable def c3788trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55b803b691812e00eda4654b803b691b9450000b1e56540000e0800036293820000d8be4580553629b1e
noncomputable def c3788trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3788trll c3788trlr
noncomputable def c3788trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x654d8bedb8195362f9665654d8be598055362f96654b8d8bf74956e362fdd20000d8be59b945362f966
noncomputable def c3788trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcab276c5eacaac9db17aba2b276c5eaedca1db17ab000076c520c0029db17ab972876c5eac00c9db17ab
noncomputable def c3788trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483162712942) c3788trrl c3788trrr
noncomputable def c3788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81124326866) c3788trl c3788trr
noncomputable def c3788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483172404425) c3788tl c3788tr
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8bf676c5b1780ed6c53149c0038000), (unpackWindows 21 3 5 0x2adc54b809732acd1592ab200672ab1556b7292e532a951522aa40049595032ae51402a80028000), c3788t⟩
theorem c3788tlll_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tlll.values = true := by
  decide +kernel
theorem c3788tllr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tllr.values = true := by
  decide +kernel
theorem c3788tll_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733499913896) c3788tlll c3788tllr (by decide +kernel) c3788tlll_closed c3788tllr_closed
theorem c3788tlrl_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tlrl.values = true := by
  decide +kernel
theorem c3788tlrr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tlrr.values = true := by
  decide +kernel
theorem c3788tlr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733170611952) c3788tlrl c3788tlrr (by decide +kernel) c3788tlrl_closed c3788tlrr_closed
theorem c3788tl_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447056444) c3788tll c3788tlr (by decide +kernel) c3788tll_closed c3788tlr_closed
theorem c3788trll_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788trll.values = true := by
  decide +kernel
theorem c3788trlr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788trlr.values = true := by
  decide +kernel
theorem c3788trl_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3788trll c3788trlr (by decide +kernel) c3788trll_closed c3788trlr_closed
theorem c3788trrl_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788trrl.values = true := by
  decide +kernel
theorem c3788trrr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788trrr.values = true := by
  decide +kernel
theorem c3788trr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483162712942) c3788trrl c3788trrr (by decide +kernel) c3788trrl_closed c3788trrr_closed
theorem c3788tr_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81124326866) c3788trl c3788trr (by decide +kernel) c3788trl_closed c3788trr_closed
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 2) c3788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483172404425) c3788tl c3788tr (by decide +kernel) c3788tl_closed c3788tr_closed
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 1161116477
noncomputable def c3789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd00ff703fd003f40ff1c00f700fd0ff3033cc03f300ff0000c030f00c03000f1
noncomputable def c3789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff300fcccfce303ccc3f330f38c0ce00f380ff2300c833f20ffc80fce
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3789t⟩
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tl.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tr.values = true := by
  decide +kernel
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 1164316477
noncomputable def c3790tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6d4001f3623150007cd8dc54001f360002cd2750c000000006000004d27180000a000143000280077a8
noncomputable def c3790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c6203e62a400024e3281000003be65794d80075648c62001d5937188007564a6e2001d5900000003281
noncomputable def c3790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3935800687832) c3790tll c3790tlr
noncomputable def c3790trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf9a4e0b6ab0000382a32c0000e080550000382a6e203e62a794d80f98a9b72803e76c62ab0000382
noncomputable def c3790trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x77cd20edca000763e55b803be9380553e69b1edc540002c7a9b50000b1ee5180002c78aab1df3e26
noncomputable def c3790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410818833182) c3790trl c3790trr
noncomputable def c3790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3786148911273) c3790tl c3790tr
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xef980ef7cd3349c0038000), (unpackWindows 14 3 5 0x156e729b2aad6e529b8ee318c63ca329b56e2a8c5402a80028000), c3790t⟩
theorem c3790tll_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790tll.values = true := by
  decide +kernel
theorem c3790tlr_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790tlr.values = true := by
  decide +kernel
theorem c3790tl_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3935800687832) c3790tll c3790tlr (by decide +kernel) c3790tll_closed c3790tlr_closed
theorem c3790trl_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790trl.values = true := by
  decide +kernel
theorem c3790trr_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790trr.values = true := by
  decide +kernel
theorem c3790tr_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410818833182) c3790trl c3790trr (by decide +kernel) c3790trl_closed c3790trr_closed
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3786148911273) c3790tl c3790tr (by decide +kernel) c3790tl_closed c3790tr_closed
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 1173916477
noncomputable def c3791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13c30ccc3f303f03fc0f3000c0c3033c0c0c
noncomputable def c3791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce0fcf00ecc3b0cec3c83f20ff7032cccb3f2
noncomputable def c3791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3791tl c3791tr
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3791t⟩
theorem c3791tl_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tl.values = true := by
  decide +kernel
theorem c3791tr_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tr.values = true := by
  decide +kernel
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3791tl c3791tr (by decide +kernel) c3791tl_closed c3791tr_closed
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 1180316477
noncomputable def c3792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff403203c4ccc3f303f13c30ff03030cf000c00f00fc00cc
noncomputable def c3792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30ec03830ec3383f2cfc8f3230cb332c3c800e
noncomputable def c3792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3792tl c3792tr
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3792t⟩
theorem c3792tl_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tl.values = true := by
  decide +kernel
theorem c3792tr_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tr.values = true := by
  decide +kernel
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3792tl c3792tr (by decide +kernel) c3792tl_closed c3792tr_closed
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 1183516477
noncomputable def c3793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032ccc83f13f300f10ff4c0c3c303f000c0cf03fc0ccc
noncomputable def c3793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f3cf38c330ccf30e033b3f2c3c83f2c03b0ce
noncomputable def c3793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3793tl c3793tr
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3793t⟩
theorem c3793tl_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tl.values = true := by
  decide +kernel
theorem c3793tr_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tr.values = true := by
  decide +kernel
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3793tl c3793tr (by decide +kernel) c3793tl_closed c3793tr_closed
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 1189916477
noncomputable def c3794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff10ff3033ccccf333fcccc0300ff00c03030f0000c33030cc3c330cc
noncomputable def c3794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfcccffe0cfcc0ff330ff8c03e303f8c03200ff4c3fd03fc80ffe
noncomputable def c3794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3794tl c3794tr
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3794t⟩
theorem c3794tl_closed : every (GhostNGram.checkLocal c3794M c3794S 2) c3794tl.values = true := by
  decide +kernel
theorem c3794tr_closed : every (GhostNGram.checkLocal c3794M c3794S 2) c3794tr.values = true := by
  decide +kernel
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 2) c3794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3794tl c3794tr (by decide +kernel) c3794tl_closed c3794tr_closed
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 1196316477
noncomputable def c3795tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef89501540000e0800000032816dac001ed52d6b0007b540000938ca0400280077a8ccda001ed50002800050c000000006000004527180000b149d4326db0007b54
noncomputable def c3795tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x557203be7180001df14830154f8a6a78aaa9df1ca6ae66001dafa6db0000a9e6dac0002a780003e293826daa0000e0ad6a8000382ccda0002a7ad6b0000a9e
noncomputable def c3795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669993264002) c3795tl c3795tr
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xef880ef7c53149c0038000), (unpackWindows 10 3 5 0x155cdad66dad36d8aaad733ccda02a80028000), c3795t⟩
theorem c3795tl_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795tl.values = true := by
  decide +kernel
theorem c3795tr_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795tr.values = true := by
  decide +kernel
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669993264002) c3795tl c3795tr (by decide +kernel) c3795tl_closed c3795tr_closed
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 1205916477
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff83f20ff7032c0f80f13330fcc3fc003033c03f030303f1
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 1212316477
noncomputable def c3797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c3797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3797tl c3797tr
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3797t⟩
theorem c3797tl_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797tl.values = true := by
  decide +kernel
theorem c3797tr_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797tr.values = true := by
  decide +kernel
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3797tl c3797tr (by decide +kernel) c3797tl_closed c3797tr_closed
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 1215516477
noncomputable def c3798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c3798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3798tl c3798tr
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3798t⟩
theorem c3798tl_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tl.values = true := by
  decide +kernel
theorem c3798tr_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tr.values = true := by
  decide +kernel
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3798tl c3798tr (by decide +kernel) c3798tl_closed c3798tr_closed
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 1218716477
noncomputable def c3799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30ff7032303003033c00f1
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3799t⟩
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  decide +kernel
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 1289316477
noncomputable def c3800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf20f380cd00c0c0c03c7032
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3800t⟩
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  decide +kernel
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 2569316477
noncomputable def c3801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03233c83ce00c40f100c0c3030300cd
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3801t⟩
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801t.values = true := by
  decide +kernel
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 3849316477
noncomputable def c3802t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf38000f0c3c803f203fc80032300c800f1000c0300c0033400f2
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3802t⟩
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802t.values = true := by
  decide +kernel
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 7689316477
noncomputable def c3803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf20f380cd00c0c0c03c7032
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3803t⟩
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  decide +kernel
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 8969316477
noncomputable def c3804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03233c83ce00c40f100c0c3030300cd
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3804t⟩
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  decide +kernel
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 10249316477
noncomputable def c3805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8032c0c833203c40cd00c0c0c3c303cd
noncomputable def c3805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfcfc8ff2c3c8cf20fc83ce
noncomputable def c3805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3805tl c3805tr
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3805t⟩
theorem c3805tl_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805tl.values = true := by
  decide +kernel
theorem c3805tr_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805tr.values = true := by
  decide +kernel
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3805tl c3805tr (by decide +kernel) c3805tl_closed c3805tr_closed
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 14089316477
noncomputable def c3806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0c8cf20f380f100c0c3030300cd
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3806t⟩
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  decide +kernel
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 15369316477
noncomputable def c3807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f0f3b03233cb3ce03340f1c3c4c0c00c3c3030c4ccd
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3807t⟩
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  decide +kernel
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 20489316477
noncomputable def c3808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f100c40f1c3c4c0c33300f000c0c30c3c3ccc
noncomputable def c3808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3803f0f3b3ce3f38cf2f3cb0cdffc40cdc0cb00e
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3808t⟩
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  decide +kernel
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 21769316477
noncomputable def c3809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf20f380cd00c0c0c03c7032
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3809t⟩
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  decide +kernel
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 23049316477
noncomputable def c3810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3ce33c83f200fc3cdc0c80f100c0c0c03340f2
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3810t⟩
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  decide +kernel
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 73356477
noncomputable def c3811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f330c0c33300f000c0c30c3c0031
noncomputable def c3811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c3033f3bfcecc0f00e0f38cf2c337032f3cb3ce
noncomputable def c3811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3811tl c3811tr
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3811t⟩
theorem c3811tl_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tl.values = true := by
  decide +kernel
theorem c3811tr_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tr.values = true := by
  decide +kernel
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3811tl c3811tr (by decide +kernel) c3811tl_closed c3811tr_closed
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 137356477
noncomputable def c3812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf20f380cd00c0c0c03c7032
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  decide +kernel
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 393356477
noncomputable def c3813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38303cfcb0f233c8ff2c0c80cd0f34f0c00c0c0c03c7332
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  decide +kernel
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 457356477
noncomputable def c3814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c0c00c0c303cc0f0c
noncomputable def c3814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cff20f38cf2c0cb332c3cb3f2
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3814t⟩
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tl.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tr.values = true := by
  decide +kernel
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 521356477
noncomputable def c3815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83cd00c80f100c0c0c3c300cd
noncomputable def c3815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cff20f383f203cb0f233cb3f2
noncomputable def c3815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3815tl c3815tr
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3815t⟩
theorem c3815tl_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tl.values = true := by
  decide +kernel
theorem c3815tr_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tr.values = true := by
  decide +kernel
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3815tl c3815tr (by decide +kernel) c3815tl_closed c3815tr_closed
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 585356477
noncomputable def c3816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f38003cfcb0f233c8ff2c0c80cd0f34f0c00c0c0c03c7332
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  decide +kernel
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 713356477
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccc3cdc0c8cf230300f100c0cf03fc00cd
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 777356477
noncomputable def c3818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103340f100c0c0cf030cf1
noncomputable def c3818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccfce33cbcf20f3bfce
noncomputable def c3818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3818tl c3818tr
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3818t⟩
theorem c3818tl_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tl.values = true := by
  decide +kernel
theorem c3818tr_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tr.values = true := by
  decide +kernel
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3818tl c3818tr (by decide +kernel) c3818tl_closed c3818tr_closed
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 1033356477
noncomputable def c3819tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ad67a651700559e9945c2ad67a651700029e9940c000000006000001e99180000a00010311a8800091c
noncomputable def c3819tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ad74cdd684055d3375a12ad74cdd68400053232812ad07a66fa16b41e99be80000000ca04002d3375a1
noncomputable def c3819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22580665320) c3819tll c3819tlr
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5a3403d32ec00000f4cbb2a3403d32ecab400f4d6646a2001db2805400f4d665ad003d3598a8d00ed746000003b5c5800280076a201500000e091a70007a352a34001e34568d00078d1d4640000e0968d00ed746
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879079477) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3d3203d00038000), (unpackWindows 11 3 5 0xb468a8d23515ad655ac055ad682ad002a00028000), c3819t⟩
theorem c3819tll_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819tll.values = true := by
  decide +kernel
theorem c3819tlr_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819tlr.values = true := by
  decide +kernel
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22580665320) c3819tll c3819tlr (by decide +kernel) c3819tll_closed c3819tlr_closed
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879079477) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 1097356477
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333cfcb0f233c8ff2c0c80cd0f34f0c00c0c0c03c7332
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 1225356477
noncomputable def c3821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccff233cb3f20f3b3320f3703203c40303030f0c03370f2
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3821t⟩
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  decide +kernel
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 1289396477
noncomputable def c3822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c7c0c00c303030300f1
noncomputable def c3822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfceff383cec0c8cf2f3cb3ce
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3822t⟩
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tl.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tr.values = true := by
  decide +kernel
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 2569396477
noncomputable def c3823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce303ccf2c3f70320f380f1c3c4c0c00c0c30c0c40fd
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3823t⟩
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  decide +kernel
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 3849396477
noncomputable def c3824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf20f380fd00c0c0c03c7032
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  decide +kernel
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 7689396477
noncomputable def c3825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3f203c8cf20f3803203f43fd0c300300030c0c03c7032
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  decide +kernel
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 10249396477
noncomputable def c3826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce303f03233c800e00c40f100c0c3030300fd
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  decide +kernel
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 14089396477
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c3c3030330f1
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffce30ff3ce33cbcf20f38fce
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 15369396477
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c3100c3c3030300f1
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f3bfce30fc3cec0c8cf2f3cb3ce
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 20489396477
noncomputable def c3829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c3fc0c8cf2003803103c4c0c00c0c3003300fd
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  decide +kernel
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 21769396477
noncomputable def c3830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccf20f380fd00c0c0c03c7032
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3830t⟩
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  decide +kernel
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 73436477
noncomputable def c3831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383c3c0c8cf2003803103c4c0c00c0c3003300fd
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  decide +kernel
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 201436477
noncomputable def c3832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c30338cf200383ce03f40f100f4c0c00c0c3000c7032
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  decide +kernel
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 393436477
noncomputable def c3833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc83ce33cb332c3cb3f20ff40f103f4c0c00c03303c33032
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  decide +kernel
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 457436477
noncomputable def c3834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383c30ff703233c833103c4ff000c0cf030300fd
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  decide +kernel
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 521436477
noncomputable def c3835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83fdc0c80f100c0c0c3c300fd
noncomputable def c3835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff20f383f203cb0f233cb3f2
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3835t⟩
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tl.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tr.values = true := by
  decide +kernel
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 585436477
noncomputable def c3836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0cff233cb3f20f3b3320ff703203c40303030f0c03f70f2
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3836t⟩
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  decide +kernel
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 713436477
noncomputable def c3837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fd3333ccc00c0c303030031
noncomputable def c3837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3cf38fcef3cb00e0f3bfce
noncomputable def c3837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3837tl c3837tr
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3837t⟩
theorem c3837tl_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837tl.values = true := by
  decide +kernel
theorem c3837tr_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837tr.values = true := by
  decide +kernel
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3837tl c3837tr (by decide +kernel) c3837tl_closed c3837tr_closed
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 841436477
noncomputable def c3838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203f70fdc0c80f1c3c4c0c00c0c30c0c703d
noncomputable def c3838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfccfceff383ce333bccecf38cf3
noncomputable def c3838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3838tl c3838tr
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3838t⟩
theorem c3838tl_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tl.values = true := by
  decide +kernel
theorem c3838tr_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tr.values = true := by
  decide +kernel
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3838tl c3838tr (by decide +kernel) c3838tl_closed c3838tr_closed
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 1033436477
noncomputable def c3839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fdc0ff7003d003c40ff1003f4300c0cf300ff0000c033f00ffc03fcc
noncomputable def c3839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3303cc03f330fcc03ce30f3830f2c3ff4c03230338cfce
noncomputable def c3839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3839tl c3839tr
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3839t⟩
theorem c3839tl_closed : every (GhostNGram.checkLocal c3839M c3839S 2) c3839tl.values = true := by
  decide +kernel
theorem c3839tr_closed : every (GhostNGram.checkLocal c3839M c3839S 2) c3839tr.values = true := by
  decide +kernel
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 2) c3839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3839tl c3839tr (by decide +kernel) c3839tl_closed c3839tr_closed
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 1097436477
noncomputable def c3840tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c733cc3cf33f3cc3c333f0cc000c030300c03033cc
noncomputable def c3840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc70ff133fc7cff13cfc7f3f1c03c433f1ccfc40ff1
noncomputable def c3840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3840tll c3840tlr
noncomputable def c3840trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033830f2cc3cbc00e003f700fd3ffc7fff1c00f4c032
noncomputable def c3840trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3f0f38c0f300f3b03ce30f3bc0f3
noncomputable def c3840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c3840trl c3840trr
noncomputable def c3840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3840tl c3840tr
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3840t⟩
theorem c3840tll_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840tll.values = true := by
  decide +kernel
theorem c3840tlr_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840tlr.values = true := by
  decide +kernel
theorem c3840tl_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3840tll c3840tlr (by decide +kernel) c3840tll_closed c3840tlr_closed
theorem c3840trl_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840trl.values = true := by
  decide +kernel
theorem c3840trr_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840trr.values = true := by
  decide +kernel
theorem c3840tr_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c3840trl c3840trr (by decide +kernel) c3840trl_closed c3840trr_closed
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 2) c3840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3840tl c3840tr (by decide +kernel) c3840tl_closed c3840tr_closed
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 1225436477
noncomputable def c3841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c8cf20f380fd00c0c0c03c43fd
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  decide +kernel
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 1295684477
noncomputable def c3842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3800cf0c3c803f203fc80032300c8300c000c0000c003c400f2
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3842t⟩
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 2) c3842t.values = true := by
  decide +kernel
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 2575692477
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf20f3800d00c0c0c03c7032
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 2575700477
noncomputable def c3844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce033c0cdc0c8cf200c40f100c0c30303000d
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  decide +kernel
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 2575708477
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3800cf0c3c803f203fc80032300c800f1000c0300c0003400f2
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 2) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 2575732477
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf20f3800d00c0c0c03c7032
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 2575740477
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3ce033f03203343cd33c80f100c43313fc003030c0cf0303000d
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 2575748477
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cd0f3403203c400d00c0c0c3c3030d
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff20f380cf33c83f2ccc80f2c3cb3f2
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 2575772477
noncomputable def c3849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f03233c83ce03c403d00c0c3030300fd
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3849t⟩
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  decide +kernel
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 2575780477
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f100f7c3d30c7c3100c3c3030300f1
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f3bfce033c3cec0c8cf2f3cb3ce
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 2575820477
noncomputable def c3851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf20f3803d00c0c0c03c7032
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  decide +kernel
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 2575828477
noncomputable def c3852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f203c8cf20f380fd0ff40f100c0c0c00f7032
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  decide +kernel
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 4239684477
noncomputable def c3853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce000f03200c0c0c03c4cf2
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  decide +kernel
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 4879684477
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4cccf3330f000c00f030300f1
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cfceff38033c0383ce33cbcf2003b3ce
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 5519684477
noncomputable def c3855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38003003f03200c0c0c03c4cf2
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  decide +kernel
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 6159684477
noncomputable def c3856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4cccf3330f000c00f030300f1
noncomputable def c3856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ffce00cc00f0f3b3ce33cbcf2c038fce
noncomputable def c3856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3856tl c3856tr
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3856t⟩
theorem c3856tl_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856tl.values = true := by
  decide +kernel
theorem c3856tr_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856tr.values = true := by
  decide +kernel
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3856tl c3856tr (by decide +kernel) c3856tl_closed c3856tr_closed
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 7695684477
noncomputable def c3857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8cf2cfc83ceccc80f1c0c8c0c00c03303c330f2
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3857t⟩
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  decide +kernel
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 8975700477
noncomputable def c3858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380cfc0c80cd0f34cf203c40310cc4cf000c0c30303000d
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3858t⟩
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  decide +kernel
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 8975732477
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3c3033103c4ff000c033033c0c0c
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3ce033f3f2cccb0f233c8ff2
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 8975748477
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10f370323030f0c00c0cf03fc0331
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc83ce033c3f203cb0f233cb3f2
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 8975780477
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd3cc7f3103c4c0cf0c4cf000c3c30f3c0331
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c3ce3f3bfcec0c8cf20ff4ffdfff7cf2
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 8975812477
noncomputable def c3862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc333f003fc330f0000c330300c3c033f0
noncomputable def c3862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c0310c03033cc0ff300331
noncomputable def c3862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c3862tll c3862tlr
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f00cfc0f3f000f30f38cfce0033cc0ce300c830f203ff4c0fd00ff4c3fd33ff403ce
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3862t⟩
theorem c3862tll_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tll.values = true := by
  decide +kernel
theorem c3862tlr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tlr.values = true := by
  decide +kernel
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c3862tll c3862tlr (by decide +kernel) c3862tll_closed c3862tlr_closed
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 11663684477
noncomputable def c3863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce0c0f03200c0c0c03c4cf2
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3863t⟩
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  decide +kernel
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 11919684477
noncomputable def c3864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f3b3f23fc8303c3cb032ccc8f0c00c0c0c03c4cf2
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3864t⟩
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  decide +kernel
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 12303684477
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbcf1c0c80f100c0c0cf030cf1
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c3330f38fceff38f33
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 12623684477
noncomputable def c3866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f3b3f23fc8333c3cb032ccc8f0c00c0c0c03c4cf2
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3866t⟩
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  decide +kernel
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 14095684477
noncomputable def c3867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33c83ce03c40303033032
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3867t⟩
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  decide +kernel
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 15375692477
noncomputable def c3868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c7c0c00c303030300f1
noncomputable def c3868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce33cbcf20f38fce
noncomputable def c3868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3868tl c3868tr
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3868t⟩
theorem c3868tl_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tl.values = true := by
  decide +kernel
theorem c3868tr_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tr.values = true := by
  decide +kernel
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3868tl c3868tr (by decide +kernel) c3868tl_closed c3868tr_closed
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 15375700477
noncomputable def c3869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3cecf3b03203370cd33c800d03c70f100c403030c0c0cc0c4c0d
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3869t⟩
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  decide +kernel
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 15375708477
noncomputable def c3870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf20f38c0d00c0c0c03c7032
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3870t⟩
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  decide +kernel
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 15375732477
noncomputable def c3871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3ce03fccf2c0c80f20fc8fcd3034ccd0c300300030c0c03c4032
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3871t⟩
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  decide +kernel
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 15375740477
noncomputable def c3872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0c340f100c43310034ff03030f3000c0c3033c0f0c
noncomputable def c3872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff233cb3f20f3b032ccc83cd0334ccd3f370f2
noncomputable def c3872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3872tl c3872tr
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3872t⟩
theorem c3872tl_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tl.values = true := by
  decide +kernel
theorem c3872tr_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tr.values = true := by
  decide +kernel
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3872tl c3872tr (by decide +kernel) c3872tl_closed c3872tr_closed
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 15375756477
noncomputable def c3873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0c8c0d33c7cf13334c3103c4c0c00c3c30f0330f1
noncomputable def c3873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcf3f0cff33ffcfffce00ff3cef3c83ce3f3b03f
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3873t⟩
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tl.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tr.values = true := by
  decide +kernel
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 15375772477
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f7c0c00c3c3030300f1
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce33cbcf20f38fce
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 15375780477
noncomputable def c3875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f7c3100c3c3030300f1
noncomputable def c3875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f3bfce03fc3cec0c8cf2f3cb3ce
noncomputable def c3875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3875tl c3875tr
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3875t⟩
theorem c3875tl_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tl.values = true := by
  decide +kernel
theorem c3875tr_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tr.values = true := by
  decide +kernel
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3875tl c3875tr (by decide +kernel) c3875tl_closed c3875tr_closed
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 15375828477
noncomputable def c3876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc0cec0c8cf20f380f130f4c0c00c3c3030c4cfd
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3876t⟩
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  decide +kernel
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 15375836477
noncomputable def c3877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf20f38c3d00c0c0c03c7032
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3877t⟩
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  decide +kernel
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 18959684477
noncomputable def c3878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4cccf3330f000c00f030300f1
noncomputable def c3878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cfc3330ff3ce3f3b00e33cbcf20f3bfce
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3878t⟩
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tl.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tr.values = true := by
  decide +kernel
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 20559684477
noncomputable def c3879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333c3f00c030f0cc00fc303f0000c0c0f0f03c0c3f0
noncomputable def c3879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc733f13cfc7f3f1003c700f1ccf30f3ccfcf3033f1
noncomputable def c3879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c3879tll c3879tlr
noncomputable def c3879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0038c0320c3cb30f2cffc4fff133fc7cff10ffc7fff1
noncomputable def c3879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc000f003f003fcc3cef033803cec0f3bc3ce
noncomputable def c3879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3879trl c3879trr
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3879t⟩
theorem c3879tll_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879tll.values = true := by
  decide +kernel
theorem c3879tlr_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879tlr.values = true := by
  decide +kernel
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c3879tll c3879tlr (by decide +kernel) c3879tll_closed c3879tlr_closed
theorem c3879trl_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879trl.values = true := by
  decide +kernel
theorem c3879trr_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879trr.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3879trl c3879trr (by decide +kernel) c3879trl_closed c3879trr_closed
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 2) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 20751684477
noncomputable def c3880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333c3f00c030f0cc00fc303f0000c0c0f0f03c0c3f0
noncomputable def c3880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc733f13cfc7f3f1003c700f1ccf30f3ccfcf3033f1
noncomputable def c3880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c3880tll c3880tlr
noncomputable def c3880trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0038c0320c3cb30f2cffc4fff133fc7cff10ffc7fff1
noncomputable def c3880trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff0003c00fc00ff30f3bc3cef033803cec0f380003
noncomputable def c3880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3880trl c3880trr
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3880t⟩
theorem c3880tll_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tll.values = true := by
  decide +kernel
theorem c3880tlr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tlr.values = true := by
  decide +kernel
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c3880tll c3880tlr (by decide +kernel) c3880tll_closed c3880tlr_closed
theorem c3880trl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880trl.values = true := by
  decide +kernel
theorem c3880trr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880trr.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3880trl c3880trr (by decide +kernel) c3880trl_closed c3880trr_closed
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 21071684477
noncomputable def c3881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc0c03000cc0c333c0f0000c000f0303c003f0
noncomputable def c3881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cbf3f103fc433f10cf3000f100fc4f3f1
noncomputable def c3881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3881tll c3881tlr
noncomputable def c3881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030000f00033000cc0ce00038c00ef003803ce
noncomputable def c3881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf03ffc0ff003f3c00ff003000fc303f
noncomputable def c3881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c3881trl c3881trr
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3881t⟩
theorem c3881tll_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tll.values = true := by
  decide +kernel
theorem c3881tlr_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tlr.values = true := by
  decide +kernel
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3881tll c3881tlr (by decide +kernel) c3881tll_closed c3881tlr_closed
theorem c3881trl_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881trl.values = true := by
  decide +kernel
theorem c3881trr_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881trr.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c3881trl c3881trr (by decide +kernel) c3881trl_closed c3881trr_closed
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 21327684477
noncomputable def c3882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cc3c330300c30fc3c3f00c333c0f000fc300f0000c000f0303c303f0
noncomputable def c3882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc7c3f1c0fc4c3f10cfc400f1c03c4f3cc0cf3333ccfcf3003f1
noncomputable def c3882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3882tll c3882tlr
noncomputable def c3882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f2300383032fffc4c0320c3c83ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c3882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fc003ff0f3b0033c00fc03cec0f38c0ce0033b00cef0338c3ce
noncomputable def c3882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c3882trl c3882trr
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3882t⟩
theorem c3882tll_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tll.values = true := by
  decide +kernel
theorem c3882tlr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tlr.values = true := by
  decide +kernel
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3882tll c3882tlr (by decide +kernel) c3882tll_closed c3882tlr_closed
theorem c3882trl_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882trl.values = true := by
  decide +kernel
theorem c3882trr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882trr.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c3882trl c3882trr (by decide +kernel) c3882trl_closed c3882trr_closed
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 21391684477
noncomputable def c3883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cc0cf33c3f00c030f0cc00fc303f0000c0c0f0f03c0c3f0
noncomputable def c3883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc4f3f1fcfc40ff1c03c433f13cf33f3cc003c733f1
noncomputable def c3883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c3883tll c3883tlr
noncomputable def c3883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cef033830f2cc3cbc00e3ffc7fff1f3fc43ff1cffc4c032
noncomputable def c3883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fff033c00fc00ffc00cc3033c0f38c3cef0f38f033
noncomputable def c3883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c3883trl c3883trr
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3883t⟩
theorem c3883tll_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tll.values = true := by
  decide +kernel
theorem c3883tlr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tlr.values = true := by
  decide +kernel
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c3883tll c3883tlr (by decide +kernel) c3883tll_closed c3883tlr_closed
theorem c3883trl_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883trl.values = true := by
  decide +kernel
theorem c3883trr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883trr.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c3883trl c3883trr (by decide +kernel) c3883trl_closed c3883trr_closed
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 21519684477
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc7f0cc0cf3000f100fc0300c000c0c0f0f03c0f0cc
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03cec00cf003f0c3cbc00efcfc40ff1300c8c0ce
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 21583684477
noncomputable def c3885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccf0fc0300ccc03003f0000c0c0f0f03c0c3f0
noncomputable def c3885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1f03c433f1ccfc400f10cf30f3ccfcf30c0f1
noncomputable def c3885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3885tll c3885tlr
noncomputable def c3885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e300c830f2cc3c8fff103fc43ff1cffc7fff1
noncomputable def c3885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003ffc3cef033803ce30f3b0033
noncomputable def c3885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3885trl c3885trr
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3885t⟩
theorem c3885tll_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tll.values = true := by
  decide +kernel
theorem c3885tlr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tlr.values = true := by
  decide +kernel
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3885tll c3885tlr (by decide +kernel) c3885tll_closed c3885tlr_closed
theorem c3885trl_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885trl.values = true := by
  decide +kernel
theorem c3885trr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885trr.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3885trl c3885trr (by decide +kernel) c3885trl_closed c3885trr_closed
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 21711684477
noncomputable def c3886tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc0cf30300c33fc3cff03c330c3f0f0fc3c0f0000c0c0f000fc00ff0
noncomputable def c3886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc40ff13cfc7f3f10ffc7ffcc003c43fccfcf300fcc3ff3033f1
noncomputable def c3886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c3886tll c3886tlr
noncomputable def c3886trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f03cfcfce03f38cfcec00cc03ce30f38c0ce0c3cbc00ef033bc3ce
noncomputable def c3886trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff03fff0fff0ffff00ff00fff003f3cfcff3f3003ff03ff
noncomputable def c3886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c3886trl c3886trr
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3886t⟩
theorem c3886tll_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tll.values = true := by
  decide +kernel
theorem c3886tlr_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tlr.values = true := by
  decide +kernel
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c3886tll c3886tlr (by decide +kernel) c3886tll_closed c3886tlr_closed
theorem c3886trl_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886trl.values = true := by
  decide +kernel
theorem c3886trr_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886trr.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c3886trl c3886trr (by decide +kernel) c3886trl_closed c3886trr_closed
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 22159684477
noncomputable def c3887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c4cccf330c0c00c3030f0300f1
noncomputable def c3887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f3bfce000f00e0f38cf2ffc7032f3cb3ce
noncomputable def c3887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3887tl c3887tr
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3887t⟩
theorem c3887tl_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887tl.values = true := by
  decide +kernel
theorem c3887tr_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887tr.values = true := by
  decide +kernel
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3887tl c3887tr (by decide +kernel) c3887tl_closed c3887tr_closed
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 22351684477
noncomputable def c3888t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff3000c03cec000c30030c3c803f1300c830cc000c0300c003c4c00e
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3888t⟩
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888t.values = true := by
  decide +kernel
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 22671684477
noncomputable def c3889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0c83f1cfc4ff1f3300f100c0c0c33330f1
noncomputable def c3889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03330cfc33cf38fcef3cb00e0f3bfce
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3889t⟩
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tl.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tr.values = true := by
  decide +kernel
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 22799684477
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f13030ccc00c00f0c3c3ccc
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff38033c0383cec0c8cf2f3cb3ce
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
