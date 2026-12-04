import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c280M : Machine 4 := unpackMachine4 7808692677
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9818ccd82ae60633360055818ccd8000accc1eb17b5800ccd8015e0633360002b33058c0000ccc2650000333018000000000600c828000180000a0001630ab30074ea0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2af606660b4002b19982d0001980ca056640003a1501563a77664abd80745f459900000a04ab9b18ccd8015ec633360009b18ccd80156ccc27b00000003281
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23003188440) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17b58003b522acc000100c009b199b420156c666d08057b199b422ae6c666d080578199b4200260666d0805580003020000c666134055b19984d01560666d08ab98199b42
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ecc63199d73b318c6675cec063199cabb318c6672becc63199cabb018c6672bec063199c13b000c6672aec003199cafb000c6675cec003199c13b018c667
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761049175567) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723097661) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3199033201d1998318c031800300018000), (unpackWindows 10 3 5 0xabd9573002602bd7b580ab599055980028000), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23003188440) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761049175567) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723097661) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 9088692677
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13c0c7f031fccf3333c3ccf300310c0f30330f0cc3f030000c0303000cc0333c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000fc00f3c30bf0cd3c00bf0c2c0337fcf100337ccf1033c70cf13f3c4f0cd
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 10368692677
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1cccf3f33cc00c7c3300c0f00330000c03030c0cc0333c
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000fc00ffc008f0c2fc30800cdc0334fcf1c33c7ccf1ff3c4f002
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 11648692677
noncomputable def c283tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x137210000d7502dc8400d75d40b7210000d75014b1800d47c80000551f40f2c3dc8400035d40000500000b0c0001547d02c30b721000003000000000000c006205000003000000147d00c00000051f41314
noncomputable def c283tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb6cb0d751f700053c35d47dc0b6cb00351f700052d47d04db0014b00351f700052c35d47dc0b7215d75d7503dc8575d75d40f7210d75d7504dc8400d75d40b7210d75d7504dc8435d75d4137215d75d750
noncomputable def c283tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 271721109509968) c283tlll c283tllr
noncomputable def c283tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x14b0d47db1900014351f40b400007d00c5012c6200000140400000000c5012c6200003505400135d751f7014b4d75d47dc0b6cb5d751f7014b4c35d47dc0014b5d751f700053d75d47dc052db00350b7c
noncomputable def c283tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x52dc5d75213114f7175d484c404dc0d75213114b7035d484c453dc0d7521312d37035d484c453dc003521310137000d484c5b2dc0000213100015751f40b452db5d47d02d14b7000d484c4b4dc00352131
noncomputable def c283tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91100774125613) c283tlrl c283tlrr
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 81830158192) c283tll c283tlr
noncomputable def c283trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x52dc0d75d4856cb7035d7521404dc0035d4856cb7000d7521453dc0035d4852d37000d7521452dc0000d4856cb700003521400005d47d04d2d37175d484c400055d47d03d0052d751f413452dc0035d485
noncomputable def c283trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x52d30d47d8420052d751f6108014f0d47d8420052c00001808014b0d47d8420004c351f610853dc5d75d4850137175d7521452dc5d75d4850137035d75214b4dc0d75d4856cb7175d75214b4dc5d75d485
noncomputable def c283trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92204583736453) c283trll c283trlr
noncomputable def c283trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x14f5d431c630004d750c718c52d30d431c630053c350c718c00130d431c630052d750c718db2d800000c0f2db2c000c718cb6cb0000d8520004d751f610852d35d47d84214b180000200c014b0d431c63
noncomputable def c283trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x136175d431fcb4d85d750c7f2d36035d431fc52d85d750c7f14f6175d431fc52d80d750c7f14f6035d431fc04d800350c7f14b6000d431fc53d800350c7f2d36000d431fc04d80d750c7f
noncomputable def c283trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91067756256355) c283trrl c283trrr
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1440379033666) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5344507273521) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1751f0d47d75d70d75c00d75d75035d40035147d00000c0000), (unpackWindows 15 3 6 0xb4dc0137053dc6cb7052dc14b6c52d30004c014f2db2c014b2c62052c6000140000), c283t⟩
theorem c283tlll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlll.values = true := by
  decide +kernel
theorem c283tllr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllr.values = true := by
  decide +kernel
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 271721109509968) c283tlll c283tllr (by decide +kernel) c283tlll_closed c283tllr_closed
theorem c283tlrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrl.values = true := by
  decide +kernel
theorem c283tlrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrr.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91100774125613) c283tlrl c283tlrr (by decide +kernel) c283tlrl_closed c283tlrr_closed
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 81830158192) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trll.values = true := by
  decide +kernel
theorem c283trlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlr.values = true := by
  decide +kernel
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92204583736453) c283trll c283trlr (by decide +kernel) c283trll_closed c283trlr_closed
theorem c283trrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrl.values = true := by
  decide +kernel
theorem c283trrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrr.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91067756256355) c283trrl c283trrr (by decide +kernel) c283trrl_closed c283trrr_closed
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1440379033666) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5344507273521) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 14208692677
noncomputable def c284tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14b00381b602dd2c00e06d80000081b4131414b1800d47c80000581b40f2c0000206d00c00000500000b0c0000000000c006205000003002d83400000c00000581b40b0c
noncomputable def c284tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x52e06d04dd0014f5d781b600004d75e06d8052d35d781b6014b4c35e06d80014b5d781b602dd2c35e06d80014f0d781b600004c35e06d80b74b5d781b60
noncomputable def c284tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1421860150112) c284tlll c284tllr
noncomputable def c284tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2d83575d75e00b60d0d75d7803d83435d75e01360d0d75d7802d83400d75e00f60d0035d7802d83400035e00f60d0000d7804d83400035e01360d0035d780
noncomputable def c284tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14b75781b40b400050e06d02d14b74381b40b400055e06d02d00001b4031404b1880000d4154d83575d75e00b188000005010000000031404014b0d47dd19
noncomputable def c284tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270537263011712) c284tlrl c284tlrr
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91109144726396) c284tll c284tlr
noncomputable def c284trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x136035d780d452d80d75e03574b6035d780d453d80d75e03514f6000d780d404d80035e03574b60000380d452d80035e03574b6000d780d4b4d80035e035
noncomputable def c284trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x52c381b610800005e06d04d0052d781b4134014b000006020136175d780d4b4d85d75e03514b6175d780d5d2d85d75e03514f6175d780d400055e06d03d
noncomputable def c284trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 198840031764533) c284trll c284trlr
noncomputable def c284trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14b6000e035bcb74b0000d85214b180000200dd2d800000d0f0053d781b610800135e06d8420004c381b610852d30e06d8420052d781b610852d35e06d842
noncomputable def c284trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2d36175e035bc52d85d780d6f14f6175e035bc04d85d780d6f14f6035e035bc04d80d780d6f0136000e035bcb4d800380d6f14b6035e035bcb4d80d780d6f
noncomputable def c284trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92187181714799) c284trrl c284trrr
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1439049373762) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91087666470965) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x5d78035e000381781b0e06d75d70d75c00d70035206d00000c0000), (unpackWindows 15 3 6 0x52dd2d36004d814f61d2d814b6052d30004c014f2dd2c014b2c62052c6000140000), c284t⟩
theorem c284tlll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlll.values = true := by
  decide +kernel
theorem c284tllr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tllr.values = true := by
  decide +kernel
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1421860150112) c284tlll c284tllr (by decide +kernel) c284tlll_closed c284tllr_closed
theorem c284tlrl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlrl.values = true := by
  decide +kernel
theorem c284tlrr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlrr.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270537263011712) c284tlrl c284tlrr (by decide +kernel) c284tlrl_closed c284tlrr_closed
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91109144726396) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trll.values = true := by
  decide +kernel
theorem c284trlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trlr.values = true := by
  decide +kernel
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 198840031764533) c284trll c284trlr (by decide +kernel) c284trll_closed c284trlr_closed
theorem c284trrl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trrl.values = true := by
  decide +kernel
theorem c284trrr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trrr.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92187181714799) c284trrl c284trrr (by decide +kernel) c284trrl_closed c284trrr_closed
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1439049373762) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91087666470965) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 15488692677
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf3c3300c0f0033c00cc30330000c030303c0c0c330
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1c00c73031003c4f33cf0cf0333ccccf3f33c
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3f3c7fcf1003343cf1c33c4ccf1f33c73cf1
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc30bc003300ff30c2cc334f0020c308f0c2
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 16768692677
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c700f1fccf3333c3ccf300310c0f0c330f0cc00330000c03030c0cc0333c
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03f3000fc0033c30b30023c00bf0c200334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 18048692677
noncomputable def c287tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1160f0035a1205583c00d68480000089d4951414b1800d68480b60f0035a1200000227520c00000500000b0c0000000000c006205000003003c81400000c00000589d48b0c
noncomputable def c287tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14b5568627580b7cb5a189d60005456862758000155a189d6000054c862758052d532189d600052cc8627580b7cb32189d6000544c8627580014b5a189d60
noncomputable def c287tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23787245868) c287tlll c287tllr
noncomputable def c287tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x52df00358b842c62000001405160f0d6321685583c358c85a0014b89d4957c4583d630c85a1560f58c321684583cc30c85a1560f30c321682d83d630c85a0b60f0d632168
noncomputable def c287tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15160c32188f452df8627522d14b60c32188f5f2d830c8623d60f2000035854014b0d685f19000000003140400007520c5012c6200003585400058627522d
noncomputable def c287tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426369993409793) c287tlrl c287tlrr
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200176358859112) c287tll c287tlr
noncomputable def c287trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x5580d68623d2d56035a188f452d80d68623d7cb6035a188f454580d68623d15161632188f4055858c8623d2d560c32188f452d858c8623d7cb61632188f4b55858c8623d
noncomputable def c287trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x56189d6128014b000006020052e189d612801518627584a60f69630c321583da0d630c8500002189d4954014b8627525560f68c30c321583da00358c85
noncomputable def c287trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23725560389) c287trll c287trlr
noncomputable def c287trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1516168623ddc055832188f772d560c8623ddc52d85a188f777cb6000003c3c52d832188f772df2c0003616852c6000008032d83c0000200c545832188f77
noncomputable def c287trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5583c35a16a2d560f58c85a8b2d83c35a16a2d160f0d685a8b5583cc3216a2cb60f58c85a8b2d56168623ddcb60f30c85a8b4583cc3216a2d160f58c85a8b
noncomputable def c287trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5877026819959) c287trrl c287trrr
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91077032237130) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5876333699645) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x168623218835a158c84c3218627400d689d48358c58c30c30c0000c0000), (unpackWindows 19 3 6 0x52df2d560055815161f2d814b6052d50005401515583d160f2d83cb7cb0052d83c82c62052c6000140000), c287t⟩
theorem c287tlll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlll.values = true := by
  decide +kernel
theorem c287tllr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tllr.values = true := by
  decide +kernel
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23787245868) c287tlll c287tllr (by decide +kernel) c287tlll_closed c287tllr_closed
theorem c287tlrl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlrl.values = true := by
  decide +kernel
theorem c287tlrr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlrr.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426369993409793) c287tlrl c287tlrr (by decide +kernel) c287tlrl_closed c287tlrr_closed
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200176358859112) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trll.values = true := by
  decide +kernel
theorem c287trlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trlr.values = true := by
  decide +kernel
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23725560389) c287trll c287trlr (by decide +kernel) c287trll_closed c287trlr_closed
theorem c287trrl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trrl.values = true := by
  decide +kernel
theorem c287trrr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trrr.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5877026819959) c287trrl c287trrr (by decide +kernel) c287trrl_closed c287trrr_closed
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91077032237130) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5876333699645) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 20608692677
noncomputable def c288tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c330f0f3cc0ff30ffcc3c33003cc00330000c03030c0cc30f30
noncomputable def c288tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff03cfc3f3f00ffc3fcf00cfc33cf0fc3c03cf03f3c333f0
noncomputable def c288tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c288tlll c288tllr
noncomputable def c288tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cf03f3cfccf00f3cc3cf0333ccccf3033c0c0f0033cf0cf0f33c
noncomputable def c288tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf1003370cf1f33c4fcf1003c700f13fcf3ff3cc00c40cf1
noncomputable def c288tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212796) c288tlrl c288tlrr
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c288tll c288tlr
noncomputable def c288trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf340fcd0cf3733cd3cf3403cdc0f34fccd0f3373ccdff337c3cd
noncomputable def c288trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30b3cc2cc308f0c2fc30bffcd3c00b3fcdf3f343fcd3ff3430c2
noncomputable def c288trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c288trll c288trlr
noncomputable def c288trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f3ff0bffc2f000ff3c20ff0b33c2ff30833c23cf0b3fc2
noncomputable def c288trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffccff30fffc3ff303ffc0fff0cfccf3ff3cfcccff
noncomputable def c288trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49983) c288trrl c288trrr
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fcc00), c288t⟩
theorem c288tlll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlll.values = true := by
  decide +kernel
theorem c288tllr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tllr.values = true := by
  decide +kernel
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c288tlll c288tllr (by decide +kernel) c288tlll_closed c288tllr_closed
theorem c288tlrl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlrl.values = true := by
  decide +kernel
theorem c288tlrr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlrr.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212796) c288tlrl c288tlrr (by decide +kernel) c288tlrl_closed c288tlrr_closed
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trll.values = true := by
  decide +kernel
theorem c288trlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trlr.values = true := by
  decide +kernel
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c288trll c288trlr (by decide +kernel) c288trll_closed c288trlr_closed
theorem c288trrl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trrl.values = true := by
  decide +kernel
theorem c288trrr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trrr.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49983) c288trrl c288trrr (by decide +kernel) c288trrl_closed c288trrr_closed
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21888692677
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c4f0f1c00c7333cfccf000f1fc0f3c3300c0f00330000c03030c0cc0333c
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c003f00fcf0c23c00bf002fc30bfcf100337ccf1033c70cf13f3c700cd
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 23168692677
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1cccf3f33cc00c7c3300c0f00330000c03030c0cc0333c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c003f00fcf0023c30bf0c2ff3c400cdc33c7ccf13f3c700cd
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 24448692677
noncomputable def c291tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55fbb09e40001eec2650ab30074ea0000beec1eb0002800058c00000000600c8280001800001eec0600002fbb058c
noncomputable def c291tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ae7ef7bba0057fbdeee80027ef7bba0ab983deee801560f7bba005783deee800260f7bba0055fbdeee8
noncomputable def c291tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679192296) c291tlll c291tllr
noncomputable def c291tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabd001ef352af20f760b4002fbdd82dcaf40003cd56640003a1559900000a0400000032810001d80ca040558e9dc99
noncomputable def c291tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bf5ef7bcd573d03def352af5ef7bcd4afd03def3504f4007bcd573d001ef352af40f7bcd413d03def35
noncomputable def c291tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755109064501) c291tlrl c291tlrr
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737795327476) c291tll c291tlr
noncomputable def c291trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab983ddb4201560f76d0805783ddb4200260f76d08055fbdd84d5cf5ef7bcd4002fbdd83d0001ef761340558000302
noncomputable def c291trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1560f3756f2bb000068f5e56003756d7958003b52015fef76d08009fbddb422ae7ef76d08ab30000403
noncomputable def c291trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23081114434) c291trll c291trlr
noncomputable def c291trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13b001e6f72ae7ef3756cabb001e6f72bec0079bdc057fbcdd5b00260f3756cab983cdd5b0157ef3756c009fbcdd5b
noncomputable def c291trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cedef79bdcafb7bde6f704edef79bdd73b03de6f72aec0f79bdcafb03de6f704ec0f79bdcabb7bde6f7
noncomputable def c291trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596385781495) c291trrl c291trrr
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23492091227) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85223927605) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7bde07bc007bdee83dd00e9eec00018000), (unpackWindows 10 3 5 0xabc9573002602bd79580ab599055980028000), c291t⟩
theorem c291tlll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlll.values = true := by
  decide +kernel
theorem c291tllr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tllr.values = true := by
  decide +kernel
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679192296) c291tlll c291tllr (by decide +kernel) c291tlll_closed c291tllr_closed
theorem c291tlrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrl.values = true := by
  decide +kernel
theorem c291tlrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrr.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755109064501) c291tlrl c291tlrr (by decide +kernel) c291tlrl_closed c291tlrr_closed
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737795327476) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trll.values = true := by
  decide +kernel
theorem c291trlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trlr.values = true := by
  decide +kernel
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23081114434) c291trll c291trlr (by decide +kernel) c291trll_closed c291trlr_closed
theorem c291trrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrl.values = true := by
  decide +kernel
theorem c291trrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrr.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596385781495) c291trrl c291trrr (by decide +kernel) c291trrl_closed c291trrr_closed
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23492091227) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85223927605) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 128708677
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03370cd00c40f100c0c3030f30f1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3000f003030cf02f008302cc0bf02
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 128716677
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0fc02c00f30303340f1c3c4c3c00c0c3000c70cd
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 24448756677
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030f00f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3c00c3c3cf0ffc3
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 131972677
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c0fc33f000c303030c0ff0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff003103c73fc33f3cfc0ff0ffc
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd0ff73fd3fc7ff1f3c43f1cfc40fd
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f338fceff3bc0e300bc023038cce
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 135172677
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffcf3f03fccff3ffc
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc703d
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfceff38ccefff7c02f03bcce
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 138372677
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f13ff3ffc00c43f1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bc02003b00efff40020ff73fd3ff7002
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033f3bfce000c3cec338ccef33b3ce
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 151172677
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x558e79b990001478ca05664000399559900000a040558e8f8dc2aee01cd79000000032812acc01cf280002d28f58c00014a3e250000528f18000000000600c828000180000a0001630002d28f6ac
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5dd6000e938ab30000403015b4a528f80088e94a3e01574a528f8008d294a3e01563a528f805580003022ae201d28f80558e947c5000b4a51eb4002d2947b500014a51f140568e94a3e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737526892461) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a5074a007400e74a3c0018000), (unpackWindows 6 3 5 0xabb80ab599055980028000), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737526892461) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 154372677
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdacdef7bc8000c3bbfba0dac8ef7bc836b201def20dacc997bc836b2cbdef20dac8e4cbc036b37932f00002800058c00000000600c8280001802acc01bfa80dac8003bc8
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6d0072cb101b43bcb2c40005dfda995990000de540558dfda9901b526432c400adeef5f459900000a0400a8eef5f4000d7bbfba0aba806f5f4002acbbd7d00000003281
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 858717928) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaba807262e002a3bc98b8000320c81600010640c080004990302000b26418b806d32f77e501b57bddf9406d49977e501b57bcb2c406d00777e501b43bddf940558000302
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30e4cd43000d793350cab30000403015639321580005e4c856000cc83350c1558ef793e0556cbde4f8155807793e002b7bc98b9755800393e0557265e4f8155def793e
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2871993902) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29312887985) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x17bdd97b8ef7932e01def7932f21de401ca4c85eef65de3bbc037de4c1c98c8300018000), (unpackWindows 9 3 5 0xda2aea0054055acc82acc00180028000), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 858717928) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2871993902) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29312887985) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 163972677
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f03f000c0c30f0c33f0
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ffcf3f03fccff3ffc
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdcfc4ff1ffc70fd
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff8cfefff7c02f0fbcfe
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 167172677
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f03f000c0c30f0c33f0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f0c40f1c3c7ffc0ff33fc3ff0031
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff1f0f70fd
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff8cfefff7c02f0fbcfe
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 170372677
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c403103c4ffc0ff33fcfff0cfcffc0c3ccfc003030c03f03fc3cfc
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cffefff8cfef00bc3ef3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 179972677
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c403103c4ffc0ff33fcfff0cfcffc0c3ccfc003030c03f03fc3cfc
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cffefff8cfef00bc3ef3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 183172677
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3ff030f33f000c0c300fc0ff0
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7ffc0ff33fc3ff0031
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff103f4cfd
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff8cfefff7c02f0fbcfe
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 131980677
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfc00c40f130f3c3c00c303030c0cfc
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f0fdf00bc0e3fc7ff1f3c43f1cfc40fd
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 135180677
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cfc00c0c3030f3cfc
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0380fdcfc4ff1ffc70fd
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 138380677
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f00bc0e000f0fd3fc7ff103f7002
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 141580677
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4cfc00c0c3030f3cfc
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0380fdcfc4ff1ffc70fd
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 147980677
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f003103c7c3c00c0c3030f0cfc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0380fdcfc4ff1ffc70fd
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
