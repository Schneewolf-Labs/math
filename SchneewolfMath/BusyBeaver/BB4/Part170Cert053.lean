import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3711M : Machine 4 := unpackMachine4 19087365577
noncomputable def c3711tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c6c0026d5a36b0009b56000b379d43800280099aa8b620026d580003ce3281000099bce080000133794000000006000004de71800000000ca04002800050e
noncomputable def c3711tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa881336bf545a002633db1b0000aa78dac0002a9ed6b0000aa7b5aa000120c055266f89f0154000120db1a80004838daa000120e2d88000aa7
noncomputable def c3711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099086678) c3711tl c3711tr
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cde00266f38000), (unpackWindows 9 3 5 0x5ad68dacd8da2d89551545a02a80028000), c3711t⟩
theorem c3711tl_closed : every (GhostNGram.checkLocal c3711M c3711S 2) c3711tl.values = true := by
  decide +kernel
theorem c3711tr_closed : every (GhostNGram.checkLocal c3711M c3711S 2) c3711tr.values = true := by
  decide +kernel
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 2) c3711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099086678) c3711tl c3711tr (by decide +kernel) c3711tl_closed c3711tr_closed
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 22927365577
noncomputable def c3712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8ff1f3c43f1ffc7ffc03c43fc00c03f03ff0cf1
noncomputable def c3712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0cf03fc3fc3ce3f38cce303bc0ef33bfce
noncomputable def c3712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3712tl c3712tr
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3712t⟩
theorem c3712tl_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712tl.values = true := by
  decide +kernel
theorem c3712tr_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712tr.values = true := by
  decide +kernel
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3712tl c3712tr (by decide +kernel) c3712tl_closed c3712tr_closed
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 24207365577
noncomputable def c3713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b0330fc83f133c83fc00c03f003c4ff2
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3713t⟩
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  decide +kernel
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 25487365577
noncomputable def c3714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce03c43f100c03f00ff0cf2
noncomputable def c3714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3714tl c3714tr
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3714t⟩
theorem c3714tl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tl.values = true := by
  decide +kernel
theorem c3714tr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tr.values = true := by
  decide +kernel
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3714tl c3714tr (by decide +kernel) c3714tl_closed c3714tr_closed
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 2447365597
noncomputable def c3715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c833f2c3ff000f103fc403fcc0ff3003c000c00ff0c03f00ffc
noncomputable def c3715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf03fcccff33033cc033303cc33ce0ffc8300e0ff38c3f3
noncomputable def c3715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3715tl c3715tr
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3715t⟩
theorem c3715tl_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715tl.values = true := by
  decide +kernel
theorem c3715tr_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715tr.values = true := by
  decide +kernel
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3715tl c3715tr (by decide +kernel) c3715tl_closed c3715tr_closed
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 5007365597
noncomputable def c3716tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5de9382aaa40000e0990d0000382ad6a03f6aa70ca80fdaa9656a03f6aa658600fdac10000000ca06b550007ec8c320001fba00000137794000000006000003d271806554001fb2000024e3281
noncomputable def c3716tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc320000349d52c013763fad54000247c00026ef4836554000247c0555de991fad6a001d5db0ca8007576656a001d5d80028009baa000af49d438aa926efc26961800261780550000483
noncomputable def c3716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3716tl c3716tr
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4dd377dde90012f49c0038000), (unpackWindows 12 3 5 0x54b15ad595ae1952aa5864258656aa655402a80028000), c3716t⟩
theorem c3716tl_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tl.values = true := by
  decide +kernel
theorem c3716tr_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tr.values = true := by
  decide +kernel
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3716tl c3716tr (by decide +kernel) c3716tl_closed c3716tr_closed
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 6287365597
noncomputable def c3717tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x938ca04002a7b99a9b6d404f7302166013dcc00000000ca04b35013dcc09cd404f73000000135794000000006000003d27180015404f7303735013dcc0
noncomputable def c3717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28009aaa2aa00027b6800055e9382000a0001438002bd2750eb6e69ee66a616da7b99a92ce69ee66a6739a7b99a9dce69ee66a550b27b9db1
noncomputable def c3717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24066628009) c3717tll c3717tlr
noncomputable def c3717trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x150b0000483642c000120edb9813d56685b604f559805500004832ce604f559a739813d566daa00027b6acc80009eda016604f559b739813d566
noncomputable def c3717trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37350009877b6d400261de16600098572cd400261de7350009877b3200002c9caa826afb27015557a607e6a80000b27daa00002c9d50b013563f
noncomputable def c3717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40563843) c3717trl c3717trr
noncomputable def c3717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656437313242) c3717tl c3717tr
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4f409aa6afabd20025e938000), (unpackWindows 19 3 5 0x10b6d50b5b73dce739ccb3980b3b321b5426a8155085996dab7354e6a2cd402a80028000), c3717t⟩
theorem c3717tll_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717tll.values = true := by
  decide +kernel
theorem c3717tlr_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717tlr.values = true := by
  decide +kernel
theorem c3717tl_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24066628009) c3717tll c3717tlr (by decide +kernel) c3717tll_closed c3717tlr_closed
theorem c3717trl_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717trl.values = true := by
  decide +kernel
theorem c3717trr_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717trr.values = true := by
  decide +kernel
theorem c3717tr_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40563843) c3717trl c3717trr (by decide +kernel) c3717trl_closed c3717trr_closed
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 2) c3717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656437313242) c3717tl c3717tr (by decide +kernel) c3717tl_closed c3717tr_closed
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 10127365597
noncomputable def c3718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf23cc40f10fc4ffc30c4cfc00c03f00ff0331
noncomputable def c3718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf00fc33ccce3f3bff20fc8ff2303b033
noncomputable def c3718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3718tl c3718tr
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3718t⟩
theorem c3718tl_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718tl.values = true := by
  decide +kernel
theorem c3718tr_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718tr.values = true := by
  decide +kernel
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3718tl c3718tr (by decide +kernel) c3718tl_closed c3718tr_closed
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 11407365597
noncomputable def c3719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e3cc8cf20fc80f10fc40fc00c03f00ff0c32
noncomputable def c3719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fcccf0f33338fcec0cc3f3
noncomputable def c3719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3719tl c3719tr
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3719t⟩
theorem c3719tl_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719tl.values = true := by
  decide +kernel
theorem c3719tr_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719tr.values = true := by
  decide +kernel
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3719tl c3719tr (by decide +kernel) c3719tl_closed c3719tr_closed
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 12687365597
noncomputable def c3720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3338fce3c38ff230380ce33c83f103c83fc00c03f003c43f2
noncomputable def c3720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f0f30fcf333c0ccc333ccf3f3
noncomputable def c3720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3720tl c3720tr
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3720t⟩
theorem c3720tl_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720tl.values = true := by
  decide +kernel
theorem c3720tr_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720tr.values = true := by
  decide +kernel
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3720tl c3720tr (by decide +kernel) c3720tl_closed c3720tr_closed
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 15247365597
noncomputable def c3721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1ccff33ffc003c730fc000c00ff0cc0f003fc
noncomputable def c3721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff03fccc0ff30ffc3fce03fc8300e0cf38c033
noncomputable def c3721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3721tl c3721tr
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3721t⟩
theorem c3721tl_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tl.values = true := by
  decide +kernel
theorem c3721tr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tr.values = true := by
  decide +kernel
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3721tl c3721tr (by decide +kernel) c3721tl_closed c3721tr_closed
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 17807365597
noncomputable def c3722tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x55a3c0009497800050002572a2956877d980f800054491ca0e0000174491c08000500000a0e14a5495d16899d31500000702000000003140400002470c50181d3000077d500000000003000000112470c0000000095d11468f4800077dd0f49d00000702
noncomputable def c3722tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x8208001df759d56a00077dd676a08001df759ca55a0095cf476a07401df64ce081d0077d93355a3c01df652c014a5d12551f0000095d1240e074c0000151f82074000731f9a8201df660768208077d981d9a81d0001cc7e005280000240da3d200001d27
noncomputable def c3722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 376720674152566) c3722tl c3722tr
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x77c02572574574490002512470001c0000), (unpackWindows 13 3 6 0x208206a08156a082075a81d29568529568f49568f81d30014a000140000), c3722t⟩
theorem c3722tl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tl.values = true := by
  decide +kernel
theorem c3722tr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tr.values = true := by
  decide +kernel
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 376720674152566) c3722tl c3722tr (by decide +kernel) c3722tl_closed c3722tr_closed
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 19087365597
noncomputable def c3723tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x236b0009b56b5ac0026d5aad88009b56000af49d43800280099aa6c6c0026d5800024e3281000137a4e080000133794000000006000003d271800000000ca04002800050e
noncomputable def c3723tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x546a04cdafe35680098cf8dac0002a9ed6b0000aa72aa299bea9c0554de989fab620002a9ed6a80004836c6a000120e36a8000483000099bd20db1b0000aa7
noncomputable def c3723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014915) c3723tl c3723tr
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99a66f9bd20025e938000), (unpackWindows 10 3 5 0x2d6b46d66c6ca8d6ad895518d5a02a80028000), c3723t⟩
theorem c3723tl_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tl.values = true := by
  decide +kernel
theorem c3723tr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tr.values = true := by
  decide +kernel
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014915) c3723tl c3723tr (by decide +kernel) c3723tl_closed c3723tr_closed
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 24207365597
noncomputable def c3724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0333338fce0fccff233c83f203c40300fc03fc0fc4c0e
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3724t⟩
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724t.values = true := by
  decide +kernel
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 25487365597
noncomputable def c3725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce03c43f100c03f00ff0cf2
noncomputable def c3725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3725tl c3725tr
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3725t⟩
theorem c3725tl_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725tl.values = true := by
  decide +kernel
theorem c3725tr_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725tr.values = true := by
  decide +kernel
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3725tl c3725tr (by decide +kernel) c3725tl_closed c3725tr_closed
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 1167533237
noncomputable def c3726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf230380f100c000c03303cd
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3726t⟩
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726t.values = true := by
  decide +kernel
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 1167533257
noncomputable def c3727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf2303800d00c00cc03c43cd
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3727t⟩
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  decide +kernel
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 1167533337
noncomputable def c3728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33333c80f10f340cc00c03300f30ff2
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3728t⟩
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  decide +kernel
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 1167533357
noncomputable def c3729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf230380f100c00cc0cc43cd
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3729t⟩
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  decide +kernel
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 1167533377
noncomputable def c3730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33333c83cd0cc83cc00c00cc03c4ff2
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3730t⟩
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  decide +kernel
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 1167533437
noncomputable def c3731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c03f003c00c0c30f0c303c
noncomputable def c3731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf230383cd03370cd33373cd
noncomputable def c3731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3731tl c3731tr
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3731t⟩
theorem c3731tl_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tl.values = true := by
  decide +kernel
theorem c3731tr_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tr.values = true := by
  decide +kernel
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3731tl c3731tr (by decide +kernel) c3731tl_closed c3731tr_closed
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 1167533457
noncomputable def c3732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c3732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2cf34fcdff37cf2
noncomputable def c3732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3732tl c3732tr
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3732t⟩
theorem c3732tl_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tl.values = true := by
  decide +kernel
theorem c3732tr_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tr.values = true := by
  decide +kernel
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3732tl c3732tr (by decide +kernel) c3732tl_closed c3732tr_closed
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 1167533477
noncomputable def c3733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303333c8c0e03c403003f03cd
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3733t⟩
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  decide +kernel
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 1167541217
noncomputable def c3734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3233c8c0e00340cd00c003103c43cd
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3734t⟩
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  decide +kernel
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 2447549217
noncomputable def c3735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec0cccf200c00f10f34c0e
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3735t⟩
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  decide +kernel
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 15247549217
noncomputable def c3736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f340cdc3373cd3fc43f1cfc40f100c0c30c3c7ff1
noncomputable def c3736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc033333bccec0ccc0e033bcf2c3c8cf2003b0ce
noncomputable def c3736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3736tl c3736tr
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3736t⟩
theorem c3736tl_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tl.values = true := by
  decide +kernel
theorem c3736tr_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tr.values = true := by
  decide +kernel
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3736tl c3736tr (by decide +kernel) c3736tl_closed c3736tr_closed
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 1167573217
noncomputable def c3737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccccf23fc80f100c03300f34c0e
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3737t⟩
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  decide +kernel
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 1167581217
noncomputable def c3738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccff230383cd00c033103c4cf2
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3738t⟩
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  decide +kernel
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 1167589217
noncomputable def c3739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccccf23fc83cd00c00f10cc8c0e
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3739t⟩
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  decide +kernel
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 8847597217
noncomputable def c3740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230383cd03c8cf203c43f100c0c303cc00cd
noncomputable def c3740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333338fcec0cf0f3
noncomputable def c3740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3740tl c3740tr
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3740t⟩
theorem c3740tl_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740tl.values = true := by
  decide +kernel
theorem c3740tr_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740tr.values = true := by
  decide +kernel
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3740tl c3740tr (by decide +kernel) c3740tl_closed c3740tr_closed
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 15247597217
noncomputable def c3741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3403cd30f3403f1cffc000f13033733f0cf3c033f0cc3c00030cc0c030f00f3c03ff0
noncomputable def c3741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f30cfc0f3f300fc0f330fccc033f300cc0cce0f338300e0c3c80cf20c3383333
noncomputable def c3741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c3741tl c3741tr
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3741t⟩
theorem c3741tl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tl.values = true := by
  decide +kernel
theorem c3741tr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tr.values = true := by
  decide +kernel
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c3741tl c3741tr (by decide +kernel) c3741tl_closed c3741tr_closed
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 21647597217
noncomputable def c3742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c380f233c8ff203c43f100c0cf03fc03cd
noncomputable def c3742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3b0330ccf3f3
noncomputable def c3742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3742tl c3742tr
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3742t⟩
theorem c3742tl_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742tl.values = true := by
  decide +kernel
theorem c3742tr_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742tr.values = true := by
  decide +kernel
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3742tl c3742tr (by decide +kernel) c3742tl_closed c3742tr_closed
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 1167613237
noncomputable def c3743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fd33c8c0e03c70f100c300c33303fd
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3743t⟩
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  decide +kernel
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 1167613257
noncomputable def c3744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccf2303b3fdc3f43fd30cb03d03c70f1333003030c0c0cc0c40fd
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3744t⟩
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  decide +kernel
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 1167613337
noncomputable def c3745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33333c80f10ff4ccc00c030c3f30ff2
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3745t⟩
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745t.values = true := by
  decide +kernel
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 1167613357
noncomputable def c3746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4cf230380f100c0cf0333033d
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3746t⟩
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746t.values = true := by
  decide +kernel
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 1167613437
noncomputable def c3747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c0efff43fd3ff4cf233f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3747t⟩
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747t.values = true := by
  decide +kernel
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 1167613457
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2303bc320ff4ffdfff4cf2
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 1167613477
noncomputable def c3749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b03333cbcf230383fd3ff7cfc00c0cfc03c7ffd
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3749t⟩
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  decide +kernel
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 1167613557
noncomputable def c3750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303333c8c0e03c403033f03fd
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3750t⟩
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  decide +kernel
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 1167621217
noncomputable def c3751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b03333cbffdf0cbcf20ff4cfdf3f40f100c3c31f0f4ffd
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3751t⟩
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  decide +kernel
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 2447629217
noncomputable def c3752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b0330ff73fd00c00f1c3c4cf2
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3752t⟩
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752t.values = true := by
  decide +kernel
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 15247629217
noncomputable def c3753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc0ecff4cf233380fdc3f40f100c0c30c3c43fd
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3753t⟩
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  decide +kernel
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 3727653217
noncomputable def c3754tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a700002810000000ca040550131cb82cd4005f2e27350017cb89cd403b72e0b350011cb80000000060000026ad1802cd403b72e27350011cb8
noncomputable def c3754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ce608e66a67399db99a9016608e66a4b3982399a99a9c0002e940599db99a99a9c001da5400001356959a9c0002274b399db99a9
noncomputable def c3754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89797249) c3754tll c3754tlr
noncomputable def c3754trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ce603b5598002a6ad50e000a0026aa8b3980ed5662a9c00263554e2800038201660be66a4b3982f99a99ce60be66a4002800050e
noncomputable def c3754trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9cd40001d7c05501357379cd40001d1cb3500097479ce6005d59805500004839ce6004559805981315662ce6005d59a7350007737
noncomputable def c3754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771349353830) c3754trl c3754trr
noncomputable def c3754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711170473) c3754tl c3754tr
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x17026a04c4008a6ad01da00240038000), (unpackWindows 9 3 5 0x4e732ce602ce6a74e6a2cd402a80028000), c3754t⟩
theorem c3754tll_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tll.values = true := by
  decide +kernel
theorem c3754tlr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tlr.values = true := by
  decide +kernel
theorem c3754tl_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89797249) c3754tll c3754tlr (by decide +kernel) c3754tll_closed c3754tlr_closed
theorem c3754trl_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754trl.values = true := by
  decide +kernel
theorem c3754trr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754trr.values = true := by
  decide +kernel
theorem c3754tr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771349353830) c3754trl c3754trr (by decide +kernel) c3754trl_closed c3754trr_closed
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711170473) c3754tl c3754tr (by decide +kernel) c3754tl_closed c3754tr_closed
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 5007653217
noncomputable def c3755tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d0b0000382000a00014394e80007cd9015556cf2e559555b3cb953a004d5b9400000032810001568ca04aa726ad9c00000000060000026ad180ca9c9ab67000000135695
noncomputable def c3755tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15404d5cdd59501357370154000120e198000048353a00002c9f2aca6ad54e2a9c0026159d0c8009ac2743200020780028009aaa2ab29ab553b2a70009856
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711644430) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9ab40048000), (unpackWindows 10 3 5 0x1d0ce5592ab2a7432a7154e565402a80028000), c3755t⟩
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tl.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tr.values = true := by
  decide +kernel
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711644430) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 6287653217
noncomputable def c3756tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33370007dda000a001ea8a7370007dda000a00010390cc80fb9b92a1803ef3040029eab40ecce603ee6e400000f55959ce603ee6e40000003281000000006000001eab1800001558ca0599980fb9b9
noncomputable def c3756tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa86000785743200002c7c05400f562fccdc0002c7d90b00003839cdc0002c7d9970000b1f9bac0000e0d0cc800776e01500000e0f339800776e4320001f76a739800776e6666001ddbb2eb0000383
noncomputable def c3756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758520704474) c3756tl c3756tr
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7aac0038000), (unpackWindows 12 3 5 0x4332cccf339ce734320ccbb3374e6e2a1802a00028000), c3756t⟩
theorem c3756tl_closed : every (GhostNGram.checkLocal c3756M c3756S 2) c3756tl.values = true := by
  decide +kernel
theorem c3756tr_closed : every (GhostNGram.checkLocal c3756M c3756S 2) c3756tr.values = true := by
  decide +kernel
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 2) c3756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758520704474) c3756tl c3756tr (by decide +kernel) c3756tl_closed c3756tr_closed
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 8847653217
noncomputable def c3757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230380fd0ff4cf20fc00f100c0c303cc03f1
noncomputable def c3757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3757t⟩
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tl.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tr.values = true := by
  decide +kernel
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 11407653217
noncomputable def c3758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf20fc40fd00c03f003c43fd
noncomputable def c3758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3758tl c3758tr
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3758t⟩
theorem c3758tl_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tl.values = true := by
  decide +kernel
theorem c3758tr_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tr.values = true := by
  decide +kernel
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3758tl c3758tr (by decide +kernel) c3758tl_closed c3758tr_closed
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 12687653217
noncomputable def c3759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38f0e3fc8c0e03383fd03c80f100c03f00fc4cf2
noncomputable def c3759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf333c0ccc333ccc00f
noncomputable def c3759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3759tl c3759tr
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3759t⟩
theorem c3759tl_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759tl.values = true := by
  decide +kernel
theorem c3759tr_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759tr.values = true := by
  decide +kernel
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3759tl c3759tr (by decide +kernel) c3759tl_closed c3759tr_closed
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 17807653217
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff7303230ff4c0fd00ff40ffd003c43ff0cffc333f0000c033f003fc00ff1
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c033303fc33ceccf3b300ecc3c8300ecc3383fce
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 2) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 2) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 2) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 19087653217
noncomputable def c3761tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1afa0007a4e7d28001e9380029e2b40e000a001e2890d78007a4e0001158ca0400000f1595000000006000001e2b1800000000ca04002800040e
noncomputable def c3761tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a1a001df1df4a000099fa528000267c05400f16afa5260000e0d0d7800099f01500000e0daf980003837d260000e0dafa000099f
noncomputable def c3761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362801230) c3761tl c3761tr
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278ac0038000), (unpackWindows 8 3 5 0xa528fa51afa21af2a1a02a00028000), c3761t⟩
theorem c3761tl_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761tl.values = true := by
  decide +kernel
theorem c3761tr_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761tr.values = true := by
  decide +kernel
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362801230) c3761tl c3761tr (by decide +kernel) c3761tl_closed c3761tr_closed
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 21647653217
noncomputable def c3762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b0330ff40f10fc43f000c0cf03fc0cf2
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3762t⟩
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  decide +kernel
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 24207653217
noncomputable def c3763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0cccce3f3b03f3fc83fd33c80f100c03f00fc4c0e
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3763t⟩
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  decide +kernel
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 25487653217
noncomputable def c3764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf383f23038cce0fc43fd00c03f003c4cf2
noncomputable def c3764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c3764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3764tl c3764tr
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3764t⟩
theorem c3764tl_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tl.values = true := by
  decide +kernel
theorem c3764tr_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tr.values = true := by
  decide +kernel
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3764tl c3764tr (by decide +kernel) c3764tl_closed c3764tr_closed
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 8847677217
noncomputable def c3765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230383fd33c83f203c43f100c0c303cc00fd
noncomputable def c3765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fcccf0f33338fcec0cc3f3
noncomputable def c3765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3765tl c3765tr
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3765t⟩
theorem c3765tl_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tl.values = true := by
  decide +kernel
theorem c3765tr_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tr.values = true := by
  decide +kernel
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3765tl c3765tr (by decide +kernel) c3765tl_closed c3765tr_closed
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 21647677217
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0333338fce0fcc3f20ff4cf203c403033c0ff00fc4c0e
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 2447685257
noncomputable def c3767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03383cec0ccc3233c803100c000c03c4c0e
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3767t⟩
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  decide +kernel
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 2447685337
noncomputable def c3768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3cec0cccf200c000c03c4c0e
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3768t⟩
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  decide +kernel
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 2447685457
noncomputable def c3769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03c0cfcf38cce0f3b03333cb0f1f0c8c3100c003c03c4c0e
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3769t⟩
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  decide +kernel
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 2447685537
noncomputable def c3770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff133c83f1cfc4ff100f00f100c00f0c3c30f1
noncomputable def c3770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ffcec0cf00f0f3b3ce3038ccef338fce
noncomputable def c3770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3770tl c3770tr
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3770t⟩
theorem c3770tl_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tl.values = true := by
  decide +kernel
theorem c3770tr_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tr.values = true := by
  decide +kernel
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3770tl c3770tr (by decide +kernel) c3770tl_closed c3770tr_closed
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 3727693217
noncomputable def c3771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3cec0cccf200c00f10034c0e
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3771t⟩
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  decide +kernel
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 3727733217
noncomputable def c3772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3cec0cccf200c00f10034c0e
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3772t⟩
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  decide +kernel
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 3727813217
noncomputable def c3773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf200f4ff1ffc4c320fc40f1c3c70f000c00f000c73f1
noncomputable def c3773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00fff3b033c03c3cecf38cce033b0cef338fce
noncomputable def c3773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3773tl c3773tr
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3773t⟩
theorem c3773tl_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tl.values = true := by
  decide +kernel
theorem c3773tr_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tr.values = true := by
  decide +kernel
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3773tl c3773tr (by decide +kernel) c3773tl_closed c3773tr_closed
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 8847685217
noncomputable def c3774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfc3cf033cccf3f33c38ff230380f100c033033c83ce
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3774t⟩
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  decide +kernel
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 15247685237
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf233c7cf133c80f100c303030330f1
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfcef0383cecf3bfce
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 15247685277
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec0cf03200c0c0c03c4cf2
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 15247685297
noncomputable def c3777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cec0cccf200c0c0c03c4c0e
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3777t⟩
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  decide +kernel
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 15247685337
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec0cc0f100c000c3030cf2
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 15247685377
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c8cf20fc8fcc00c0c0c33300f1
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303ff0330c383ce00cc0f3
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 15247685597
noncomputable def c3780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cec0cccf200c0c3c03c4c0e
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3780t⟩
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  decide +kernel
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 16527693217
noncomputable def c3781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f3c4c0d33cb0f100c303003c4cf1
noncomputable def c3781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfcef0383cecf3bfce
noncomputable def c3781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3781tl c3781tr
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3781t⟩
theorem c3781tl_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tl.values = true := by
  decide +kernel
theorem c3781tr_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tr.values = true := by
  decide +kernel
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3781tl c3781tr (by decide +kernel) c3781tl_closed c3781tr_closed
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 21647733217
noncomputable def c3782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0f34cf23fc8ff003c4cf000c03300fc03f1
noncomputable def c3782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3ff0f3cfcf0330f38fcecccf03f
noncomputable def c3782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3782tl c3782tr
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3782t⟩
theorem c3782tl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tl.values = true := by
  decide +kernel
theorem c3782tr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tr.values = true := by
  decide +kernel
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3782tl c3782tr (by decide +kernel) c3782tl_closed c3782tr_closed
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 21647757217
noncomputable def c3783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383f203c8cf23fc80f10fc43f000c0cf03fc03cd
noncomputable def c3783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3ff333c3cf0330f38fce0ccf3f3
noncomputable def c3783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3783tl c3783tr
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3783t⟩
theorem c3783tl_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783tl.values = true := by
  decide +kernel
theorem c3783tr_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783tr.values = true := by
  decide +kernel
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3783tl c3783tr (by decide +kernel) c3783tl_closed c3783tr_closed
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 21647813217
noncomputable def c3784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc43fd33c8ff000c0cf00fc00f1
noncomputable def c3784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0f38fcec0cc0ff
noncomputable def c3784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3784tl c3784tr
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3784t⟩
theorem c3784tl_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784tl.values = true := by
  decide +kernel
theorem c3784tr_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784tr.values = true := by
  decide +kernel
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3784tl c3784tr (by decide +kernel) c3784tl_closed c3784tr_closed
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 21647837217
noncomputable def c3785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383fd33c83f23fc00f100c0cf00fc03f1
noncomputable def c3785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f30f38fcec0cf03f
noncomputable def c3785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3785tl c3785tr
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3785t⟩
theorem c3785tl_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tl.values = true := by
  decide +kernel
theorem c3785tr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tr.values = true := by
  decide +kernel
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3785tl c3785tr (by decide +kernel) c3785tl_closed c3785tr_closed
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 2447845337
noncomputable def c3786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcc3cfccccf0ec0cf0f33fc80f133c80cc00c03300f30c0e
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3786t⟩
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  decide +kernel
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 2447845537
noncomputable def c3787tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30fc3c3f0c00f3c0f0000c30030303c003f0
noncomputable def c3787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff13cfc7f3f103fc433f1003c4c0f1f03c733f1
noncomputable def c3787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c3787tll c3787tlr
noncomputable def c3787trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cecc038f0cefc33b30f23ffc7fff10c3c8300e
noncomputable def c3787trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3c03cf30f3cc0cffcf38c033f003fc0cf
noncomputable def c3787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3787trl c3787trr
noncomputable def c3787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3787tl c3787tr
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3787t⟩
theorem c3787tll_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787tll.values = true := by
  decide +kernel
theorem c3787tlr_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787tlr.values = true := by
  decide +kernel
theorem c3787tl_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c3787tll c3787tlr (by decide +kernel) c3787tll_closed c3787tlr_closed
theorem c3787trl_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787trl.values = true := by
  decide +kernel
theorem c3787trr_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787trr.values = true := by
  decide +kernel
theorem c3787tr_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3787trl c3787trr (by decide +kernel) c3787trl_closed c3787trr_closed
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 2) c3787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3787tl c3787tr (by decide +kernel) c3787tl_closed c3787tr_closed
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 3727893217
noncomputable def c3788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcc3cfccccf0ec0cf0f33fc83cd33c80f100c03300334c0e
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3788t⟩
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  decide +kernel
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 3727973217
noncomputable def c3789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100fc7003130fc3c3f0003c7c0f000fc300f0000c000f0303c303f0
noncomputable def c3789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff13ffc7cff1c3fc4cff10ffc4f3f1fcfc433f130fc7c3f1ccfc40ff1
noncomputable def c3789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c3789tll c3789tlr
noncomputable def c3789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ce0cf3b30ce0c03830ce3c33830320c3c800fd000f7003dc03f730f2
noncomputable def c3789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3c03cf3033fc0cfc0f3fc00f0033cc0333cf3bf3ce3003f00cf
noncomputable def c3789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c3789trl c3789trr
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3789t⟩
theorem c3789tll_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tll.values = true := by
  decide +kernel
theorem c3789tlr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tlr.values = true := by
  decide +kernel
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c3789tll c3789tlr (by decide +kernel) c3789tll_closed c3789tlr_closed
theorem c3789trl_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789trl.values = true := by
  decide +kernel
theorem c3789trr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789trr.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c3789trl c3789trr (by decide +kernel) c3789trl_closed c3789trr_closed
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 8847845217
noncomputable def c3790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcc3cfc0cf333c3ccff230380f100c033033c8f0e
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3790t⟩
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  decide +kernel
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 10127845217
noncomputable def c3791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0ec0cccf200c033103c4ff2
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3791t⟩
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  decide +kernel
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 15247845237
noncomputable def c3792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc0ec0cc3ff03c70f100c300c3330cf2
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3792t⟩
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  decide +kernel
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 15247845277
noncomputable def c3793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc03ff03f3b0033300cc30f23003800f1000c030cc303c8300e
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3793t⟩
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 2) c3793t.values = true := by
  decide +kernel
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 15247845337
noncomputable def c3794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcc3ffccccf0ec0cf0f33fc80f133c8ccc00c030c3f30c0e
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3794t⟩
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  decide +kernel
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 15247845377
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0c3b03303cccf20fc8fcc00c0ccc03c4c0e
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 15247845477
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff03b0330ffccf2f3cbcfc00c0cfc03c4c0e
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 15247845597
noncomputable def c3797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff303b03303c403033f0cf2
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3797t⟩
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  decide +kernel
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 21647861217
noncomputable def c3798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f100340cd3fc003100c0cf00fc00f1
noncomputable def c3798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3b03333c8c0e333b03f
noncomputable def c3798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3798tl c3798tr
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3798t⟩
theorem c3798tl_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tl.values = true := by
  decide +kernel
theorem c3798tr_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tr.values = true := by
  decide +kernel
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3798tl c3798tr (by decide +kernel) c3798tl_closed c3798tr_closed
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 21647869217
noncomputable def c3799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f10f34cf20fc0ff000c00f033c00f1
noncomputable def c3799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc03f33383ce3f3b03f
noncomputable def c3799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3799tl c3799tr
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3799t⟩
theorem c3799tl_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tl.values = true := by
  decide +kernel
theorem c3799tr_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tr.values = true := by
  decide +kernel
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3799tl c3799tr (by decide +kernel) c3799tl_closed c3799tr_closed
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 21647877217
noncomputable def c3800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83f10f34ff000c0cf00fc00f1
noncomputable def c3800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3338fcec0cc0ff
noncomputable def c3800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3800tl c3800tr
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3800t⟩
theorem c3800tl_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800tl.values = true := by
  decide +kernel
theorem c3800tr_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800tr.values = true := by
  decide +kernel
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3800tl c3800tr (by decide +kernel) c3800tl_closed c3800tr_closed
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 21647893217
noncomputable def c3801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230383f10f34cf20fc0ff000c033033c00f1
noncomputable def c3801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ffcccf0f33338fcec0cf3f3
noncomputable def c3801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3801tl c3801tr
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3801t⟩
theorem c3801tl_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801tl.values = true := by
  decide +kernel
theorem c3801tr_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801tr.values = true := by
  decide +kernel
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3801tl c3801tr (by decide +kernel) c3801tl_closed c3801tr_closed
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 21647901217
noncomputable def c3802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10f34ff000c0cf00fc0331
noncomputable def c3802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff0333038cce3f3b03f
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3802t⟩
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tl.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tr.values = true := by
  decide +kernel
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 21647909217
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383f20cc8cf23fc80f10fc43f000c0cf03fc03cd
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3ff0f30fcf3333f3b03303cf3f3
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 21647917217
noncomputable def c3804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383f203c8cf23fc80f10fc43f000c0cf03fc03cd
noncomputable def c3804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3ff0f30fcc3333f3b033cccf3f3
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3804t⟩
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tl.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tr.values = true := by
  decide +kernel
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 21647949217
noncomputable def c3805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff0333338fcec0fccf20fc43fd3fc003033c03f003c4c0e
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3805t⟩
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  decide +kernel
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 21647973217
noncomputable def c3806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff0333338fcec0fccf20fc43fd3fc003033c03f003c4c0e
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3806t⟩
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  decide +kernel
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 21647981217
noncomputable def c3807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff0333338fcec0fccf20fc43fd3fc003033c03f003c4c0e
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3807t⟩
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  decide +kernel
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 21647989217
noncomputable def c3808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43fd33c8ff000c0cf00fc00f1
noncomputable def c3808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3808t⟩
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  decide +kernel
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 21647997217
noncomputable def c3809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43fd33c8ff000c0cf00fc00f1
noncomputable def c3809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3809tl c3809tr
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3809t⟩
theorem c3809tl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tl.values = true := by
  decide +kernel
theorem c3809tr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tr.values = true := by
  decide +kernel
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3809tl c3809tr (by decide +kernel) c3809tl_closed c3809tr_closed
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 2508813257
noncomputable def c3810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc00d00c00cc03c4c0e
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3810t⟩
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  decide +kernel
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 2508837257
noncomputable def c3811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc300e000cc00f1000c000cc00034c033
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3811t⟩
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 2) c3811t.values = true := by
  decide +kernel
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 2508853257
noncomputable def c3812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc00d00c00cc03c4c0e
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  decide +kernel
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 2508877257
noncomputable def c3813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c380cd0f34c0e03c400d00c00cc0f3030d
noncomputable def c3813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3cfccff303cf0f3c0cc333cccccf3
noncomputable def c3813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3813tl c3813tr
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813tl_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tl.values = true := by
  decide +kernel
theorem c3813tr_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tr.values = true := by
  decide +kernel
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3813tl c3813tr (by decide +kernel) c3813tl_closed c3813tr_closed
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 2508933257
noncomputable def c3814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c3814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cfc0cccf33038ccef33bcf3
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3814t⟩
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tl.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tr.values = true := by
  decide +kernel
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 2508941257
noncomputable def c3815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc03d00c00cc03c4c0e
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3815t⟩
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  decide +kernel
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 2508957257
noncomputable def c3816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c0f3303b03333cc03d03f43cc00c00cc03c43fd
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  decide +kernel
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 2508805277
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc300e000cc00f1000c000cc00038c033
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 2508805337
noncomputable def c3818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c380f130380cc00c03300f33033
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3818t⟩
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  decide +kernel
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 2509765357
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0833103c4c0203303cc00c000c0c30031
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf3cfccff3c0cf3333f08c0e3c3b0f3
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 2511365357
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3cff2303b0330cc40f100c00cc0f30cf2
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 2509125377
noncomputable def c3821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc30200c00cc03c4c0e
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3821t⟩
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  decide +kernel
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 2509765377
noncomputable def c3822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c3830230383cc00c00cc03c7033
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3822t⟩
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  decide +kernel
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 2510725377
noncomputable def c3823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccbcf10cc80f100c00ccc330cf1
noncomputable def c3823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccf3303bc0ec0cfcf3
noncomputable def c3823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3823tl c3823tr
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3823t⟩
theorem c3823tl_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tl.values = true := by
  decide +kernel
theorem c3823tr_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tr.values = true := by
  decide +kernel
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3823tl c3823tr (by decide +kernel) c3823tl_closed c3823tr_closed
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 2511525377
noncomputable def c3824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c3833230383cc00c00cc03c7033
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  decide +kernel
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 2508869437
noncomputable def c3825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f3c3c00c3c3030f00fc
noncomputable def c3825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038ccdf3340f1cff0ffcfff30f1
noncomputable def c3825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3825tll c3825tlr
noncomputable def c3825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fcf3c3cccf3c0cf30e3c3bf0e03cc3f3
noncomputable def c3825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3825tl c3825tr
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3825t⟩
theorem c3825tll_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tll.values = true := by
  decide +kernel
theorem c3825tlr_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tlr.values = true := by
  decide +kernel
theorem c3825tl_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3825tll c3825tlr (by decide +kernel) c3825tll_closed c3825tlr_closed
theorem c3825tr_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tr.values = true := by
  decide +kernel
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3825tl c3825tr (by decide +kernel) c3825tl_closed c3825tr_closed
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 2508813457
noncomputable def c3826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c3826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f03b03333cc3cf
noncomputable def c3826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3826tl c3826tr
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3826t⟩
theorem c3826tl_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tl.values = true := by
  decide +kernel
theorem c3826tr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tr.values = true := by
  decide +kernel
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3826tl c3826tr (by decide +kernel) c3826tl_closed c3826tr_closed
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 2508837457
noncomputable def c3827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00c00fc03c4c0e
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  decide +kernel
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 2508869457
noncomputable def c3828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf30fcf0330c3803303cc00e3334fcd03c403003f03fc3034c0e
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3828t⟩
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  decide +kernel
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 2508877457
noncomputable def c3829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3003cc0d00c00fc03c4c0e
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  decide +kernel
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 2508933457
noncomputable def c3830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc3d00c00fc03c4c0e
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3830t⟩
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  decide +kernel
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 2508941457
noncomputable def c3831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f73f13fc7ff103c70f100c00fcc3f03f1
noncomputable def c3831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cfc0cccf33038ccef33bcf3
noncomputable def c3831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3831tl c3831tr
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3831t⟩
theorem c3831tl_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tl.values = true := by
  decide +kernel
theorem c3831tr_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tr.values = true := by
  decide +kernel
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3831tl c3831tr (by decide +kernel) c3831tl_closed c3831tr_closed
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 2508949457
noncomputable def c3832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f30f4c0e00c00fc03c40ce
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  decide +kernel
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 2508805477
noncomputable def c3833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfc0cccf303c403003f0c0e
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  decide +kernel
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 2508805537
noncomputable def c3834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30fc3c3f0c00f3c0f0000c30030303c003f0
noncomputable def c3834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff13cfc7f3f103fc433f1003c4c0f1f03c733f1
noncomputable def c3834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c3834tll c3834tlr
noncomputable def c3834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cefc33833ce3cf3b300e3ffc7fff10c038f0ce
noncomputable def c3834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3c03cf30f3cc0cf0c3cf30f3f003fc0cf
noncomputable def c3834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3834trl c3834trr
noncomputable def c3834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3834tl c3834tr
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3834t⟩
theorem c3834tll_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834tll.values = true := by
  decide +kernel
theorem c3834tlr_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834tlr.values = true := by
  decide +kernel
theorem c3834tl_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c3834tll c3834tlr (by decide +kernel) c3834tll_closed c3834tlr_closed
theorem c3834trl_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834trl.values = true := by
  decide +kernel
theorem c3834trr_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834trr.values = true := by
  decide +kernel
theorem c3834tr_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3834trl c3834trr (by decide +kernel) c3834trl_closed c3834trr_closed
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 2) c3834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3834tl c3834tr (by decide +kernel) c3834tl_closed c3834tr_closed
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 2509765577
noncomputable def c3835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330380f10f080fc00c03300ff0f0e
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3835t⟩
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  decide +kernel
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 2511525577
noncomputable def c3836tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1003c4c0f1f03c400fc000c30030c00f300fc
noncomputable def c3836tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f23ffc7fff1303c83ff13cfc7f3f103fc73ff1
noncomputable def c3836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c3836tll c3836tlr
noncomputable def c3836trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cefc33833ce3cf3b300e30fcbc3f20c038f0ce
noncomputable def c3836trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3c03cf30f3cc0cf0c3cf30f3f003fc0cf
noncomputable def c3836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3836trl c3836trr
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3836t⟩
theorem c3836tll_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836tll.values = true := by
  decide +kernel
theorem c3836tlr_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836tlr.values = true := by
  decide +kernel
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c3836tll c3836tlr (by decide +kernel) c3836tll_closed c3836tlr_closed
theorem c3836trl_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836trl.values = true := by
  decide +kernel
theorem c3836trr_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836trr.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3836trl c3836trr (by decide +kernel) c3836trl_closed c3836trr_closed
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 2) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 3788813237
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd00c000c03c4c0e
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 3788813297
noncomputable def c3838t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc300e000cc00f1000c0000c00334c033
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3838t⟩
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 2) c3838t.values = true := by
  decide +kernel
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 3788813337
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd00c000c03c4c0e
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 3788813397
noncomputable def c3840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c380cd0f34c0e03303cc00c000c0c300f1
noncomputable def c3840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3cfccff303cf0f3c0cc333cccccf3
noncomputable def c3840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3840tl c3840tr
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840tl_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tl.values = true := by
  decide +kernel
theorem c3840tr_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tr.values = true := by
  decide +kernel
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3840tl c3840tr (by decide +kernel) c3840tl_closed c3840tr_closed
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 3788813437
noncomputable def c3841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303b03333cc0f100c0c3000f00cd
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  decide +kernel
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 3788813497
noncomputable def c3842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f03330cccf300340cd00c003c03c4c0e
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  decide +kernel
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 3788813557
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd00c003c03c4c0e
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 3788813597
noncomputable def c3844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c0f3303b03333cc0f103340fc00c003c0ff03cd
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  decide +kernel
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 3788981217
noncomputable def c3845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337cf100340cd03c70f100c303000c4cf1
noncomputable def c3845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3303bc0ec0cfcf3
noncomputable def c3845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3845tl c3845tr
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3845t⟩
theorem c3845tl_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845tl.values = true := by
  decide +kernel
theorem c3845tr_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845tr.values = true := by
  decide +kernel
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3845tl c3845tr (by decide +kernel) c3845tl_closed c3845tr_closed
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 3790581217
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf33cc3cf3038ccd30cb033c0370f1003403100c3c3003c40cd
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 3788829217
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc300e000cc00cd000c000f100038c033
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 2) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 3788997217
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcf103370cd03c70f100c303000c4cf1
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf3f03b03333cc00f
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 3790597217
noncomputable def c3849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03c3cf33ccc0ec0cc00f33370f1033403100c3c3003c4c32
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3849t⟩
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  decide +kernel
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 3788853217
noncomputable def c3850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c383cd30380f100c03300337033
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3850t⟩
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  decide +kernel
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 3789029217
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30080cdc334ff10fc73f1ffc4cf103c70f1c3c0030c0c00f000c7cf1
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc03ccf3f3cc3cff33bc0e333bf02cc08f02303b033
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 3789829217
noncomputable def c3852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c3830230380cd00c00f10f37033
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  decide +kernel
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 3791429217
noncomputable def c3853tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4de6284000000328100014d8ca04b141e9bcb8000000006000001e9b18001507a6f2e23141e9bcb8
noncomputable def c3853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7a6d03a28700076d1000a00010390e50007a4d2c634de6286318d3798a10014001e934a8700076d1
noncomputable def c3853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23844067489) c3853tll c3853tlr
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c5003d1dbc05400f476f2c5003d1dbe28700f3537000a001e68ca8700f3537439a001e76dcdb00003838c627a6d198054000038301627a6d19800000f4daa2a1c03d36aa28700f4daa2c627a6d19800000f3517
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1161386003230) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3d3603d00038000), (unpackWindows 11 3 5 0x118c4b1880b18a1c54390e6c6282c5002a00028000), c3853t⟩
theorem c3853tll_closed : every (GhostNGram.checkLocal c3853M c3853S 2) c3853tll.values = true := by
  decide +kernel
theorem c3853tlr_closed : every (GhostNGram.checkLocal c3853M c3853S 2) c3853tlr.values = true := by
  decide +kernel
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 2) c3853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23844067489) c3853tll c3853tlr (by decide +kernel) c3853tll_closed c3853tlr_closed
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 2) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 2) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1161386003230) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 3788893237
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd33c7cf103f40f100c303030330f1
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f03b03333cc3cf
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 3788893297
noncomputable def c3855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0fd00c0c0c03c4c0e
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  decide +kernel
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 3788893337
noncomputable def c3856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303b03333cc0f100c000c30300fd
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3856t⟩
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  decide +kernel
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 3788893497
noncomputable def c3857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cff0ccc0ec0cccf303f70f1c0f4c3c00c0c3003c70fd
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3857t⟩
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  decide +kernel
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 3788893537
noncomputable def c3858tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcf0fc0303c003f303f0000c0303000fc0c3f0
noncomputable def c3858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c3858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3858tll c3858tlr
noncomputable def c3858trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3b33ce3cf38300ec00f400fdc03f433ce
noncomputable def c3858trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3f03cf30f3fc0cf0c3cf30f33033c03cf
noncomputable def c3858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3858trl c3858trr
noncomputable def c3858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3858tl c3858tr
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3858t⟩
theorem c3858tll_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858tll.values = true := by
  decide +kernel
theorem c3858tlr_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858tlr.values = true := by
  decide +kernel
theorem c3858tl_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3858tll c3858tlr (by decide +kernel) c3858tll_closed c3858tlr_closed
theorem c3858trl_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858trl.values = true := by
  decide +kernel
theorem c3858trr_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858trr.values = true := by
  decide +kernel
theorem c3858tr_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3858trl c3858trr (by decide +kernel) c3858trl_closed c3858trr_closed
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 2) c3858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3858tl c3858tr (by decide +kernel) c3858tl_closed c3858tr_closed
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 3789061217
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f7cf130f40fd03c70f100c3030f0c4cf1
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3303bc0ec0cfcf3
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 3790661217
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3d03f70fd03c70f100c3c30f0c4c3d
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3f0c8c0ec0cfcf3
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
