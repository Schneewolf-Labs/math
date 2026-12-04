import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2044M : Machine 4 := unpackMachine4 16577452477
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30cfc0dc00bc33f3c40f133c4c0c00c3030f030c0d
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 16577460477
noncomputable def c2045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc334c0d0337002c3c703103c4c0c00c0c3000c400d
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2045t⟩
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  decide +kernel
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 16577468477
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc008c3303c40303030c0d
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16577476477
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f13034c3100c3c3030300f1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3333cc0ff
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 16577516477
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd33c7cf13034c31f0c4c0c00c3c30f0300f1
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3cfff3f03fcc3ff0ffc33c008c3300fc33f
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 16577532477
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30cfcfdc00bc33f0f40f130f4c0c00c3c30f030cfd
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 16577540477
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30cfcfdc00bc33f0f40f130f4c0c00c3c30f0c4cfd
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 16577556477
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cc0ff30f7c3d00c0c0c03c7002
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 21700644477
noncomputable def c2052tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x292a397192cb4a8e5c64b0a8b000692ca4a8003a4b2d2a000e92c000a0001030002996d40c00000000600000196d180000115b4600002c56d40c
noncomputable def c2052tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2549000073a9524072e919169000071a0150032ecd80542e2bb360000000ca040002da3281a4a915c64b2d2a457192c2a2d15c64b00540000302
noncomputable def c2052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724567529772) c2052tll c2052tlr
noncomputable def c2052trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8b000e5cba4a8e5c572c002c5715a3a4a8003972ed2a000e5cb0000b8ada5c00280065a39524b8ae9191692e2ba460000032da5c002b9715a3
noncomputable def c2052trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150b8ae36e5492e2b8d345a4b8ae34c05401cb8db2a2d15c572e54901cb8d32a2ce5c572e92a45715cbb4a915c572d16901cb8d3
noncomputable def c2052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103710975435) c2052trl c2052trr
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196418710086) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22b8b971001d15b4cb6ae2b0396032c0030000), (unpackWindows 8 3 5 0x2a2d695292a22d2952402a00028000), c2052t⟩
theorem c2052tll_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tll.values = true := by
  decide +kernel
theorem c2052tlr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tlr.values = true := by
  decide +kernel
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724567529772) c2052tll c2052tlr (by decide +kernel) c2052tll_closed c2052tlr_closed
theorem c2052trl_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052trl.values = true := by
  decide +kernel
theorem c2052trr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052trr.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103710975435) c2052trl c2052trr (by decide +kernel) c2052trl_closed c2052trr_closed
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196418710086) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 21707044477
noncomputable def c2053tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a28001a4b8a8a3a3192e0000b68ca04054000030245240001c68002996d40c000b15b5030000456d18000000000600000196d180000a00010300000003281
noncomputable def c2053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29293a319464524e8c651a92901d19464524074651a5293a3194694a4003a51a929000e9460150032e8d8054462ba3694a40001cea52901d1946
noncomputable def c2053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724312463662) c2053tll c2053tlr
noncomputable def c2053trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8a000e8cb94a4074632c002c6315a394a4003a32e929000e8cb000118ada5c00280065a3a4a518c651914946319460000032da5c002ba315a3
noncomputable def c2053trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5401d18d3015118c634e92946318cb452518c632ca8a46318cb4524e8c632ca8a3a318cb4524074632e5293a318cba4a4e8c632e52946318cb
noncomputable def c2053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828506306763) c2053trl c2053trr
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2318ba3103a2003a2b6996d8c56032c0030000), (unpackWindows 7 3 5 0x5451149525294a402a00028000), c2053t⟩
theorem c2053tll_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tll.values = true := by
  decide +kernel
theorem c2053tlr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tlr.values = true := by
  decide +kernel
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724312463662) c2053tll c2053tlr (by decide +kernel) c2053tll_closed c2053tlr_closed
theorem c2053trl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053trl.values = true := by
  decide +kernel
theorem c2053trr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053trr.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828506306763) c2053trl c2053trr (by decide +kernel) c2053trl_closed c2053trr_closed
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 21710244477
noncomputable def c2054tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc0cf30300c33fc3cff03c330c3f0f0fc3c0f0000c0c0f000fc00ff0
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc40ff13cfc7f3f10ffc7ffcc003c43fccfcf300fcc3ff3033f1
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2054tll c2054tlr
noncomputable def c2054trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f03cf003333f3bcfce0c0ccc3cef0f3bc0cef0038c0ce00f380fce
noncomputable def c2054trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff03fff0fff0ffff00ff00fff003f3cfcff3f3003ff03ff
noncomputable def c2054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2054trl c2054trr
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2054t⟩
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tll.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlr.values = true := by
  decide +kernel
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054trl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trl.values = true := by
  decide +kernel
theorem c2054trr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trr.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2054trl c2054trr (by decide +kernel) c2054trl_closed c2054trr_closed
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 21723044477
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30023008fcc03c43f13030f0c00c00f00fc0ccc
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03ff3ce30ccf33c03b30e3c0b0c2cf0b0ce
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 21726244477
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023f300f10fc4f0c00c03f03030ccc
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf38c333ccf30ec30b3c2c03b0ce
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 21742244477
noncomputable def c2057tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15404e5b60af501396d8015e0ae54d0af782b95347bde0ae54d005781395342bde04e54d0002800050c000000006000001a33180000a68cd431ef78139534
noncomputable def c2057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57a72d7a92bde9cb5ea400000032810001198ca04002a72d7a92bd4006edd1ef5001bb7401540ae5b60af502b96d87bd40ae5b6005500dbb74
noncomputable def c2057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127352272600) c2057tll c2057tlr
noncomputable def c2057trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef50015ee67aac0003bb8af50009ee67bd40027b98af50015ee67bdf5cb5ea40550000302000b5cb5ea4057d72d7a92bdf5cb5ea405500d1ece
noncomputable def c2057trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaab0015cf77aac00573ddeae8000dd72aac00273ddeab0009cf77aba000369c00280068ab55ba000120c00000d199755ba0002a6caae8006dc7
noncomputable def c2057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733097258734) c2057trl c2057trr
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128063158185) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x57204e400a9a3301a200240030000), (unpackWindows 10 3 5 0x1eab15567bde57bc057bdea2bd402a80028000), c2057t⟩
theorem c2057tll_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tll.values = true := by
  decide +kernel
theorem c2057tlr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tlr.values = true := by
  decide +kernel
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127352272600) c2057tll c2057tlr (by decide +kernel) c2057tll_closed c2057tlr_closed
theorem c2057trl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trl.values = true := by
  decide +kernel
theorem c2057trr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trr.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733097258734) c2057trl c2057trr (by decide +kernel) c2057trl_closed c2057trr_closed
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128063158185) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 21751844477
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13f33fcc33c4cccf330c0c00c03f0f0303cc
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3303ff0fe0ffb03effc700203fb3fe
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 21755044477
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002cc08fcc03c43f13030f0c00c00f00fc0ccc
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03ff3fe30ccf33c0fb33e330b3c23f0b0fe
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 21758244477
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff303fcc33c3fb3fe33cf00203c43f133300300fc0c0c3f3303e
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 22980644477
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f100fc7f0cc003c4c0f1cc03030cc000c300300c030f0cc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fc3033cc0cc00ff30008c00eccfc4f3f1fcfc7c00e
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 22987044477
noncomputable def c2062tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x168001a4b805a01d192e000115b4a0405400003022d240001c68002c62ba340000000ca0400280cba3400000000600002800040c000ae8ae8d0000196d281
noncomputable def c2062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4a4e8c6518b493a31946a4a40746518b4901d194694a4e8c651a929000e9462d24003a51a929000073a016918c64ba529000073a94a4003a51a52901d1946
noncomputable def c2062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24220211502) c2062tll c2062tlr
noncomputable def c2062trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a4074632e92901d18cba4a4003a32cb49000e8cb0168003a32c000462b697000a001968c00000cb697a4a518c6518b4946319460000e8ada5e529000e8cb
noncomputable def c2062trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae8c574c002c6315d32d2518c632c05a46318cb000a074574c05a3a318cb94a518c632e9293a318cb0168074632e5293a318cb2d24e8c632e92946318cb
noncomputable def c2062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775511939275) c2062trl c2062trr
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x463174620744007462b7456032c0030000), (unpackWindows 6 3 5 0x5a1692a4a529480028000), c2062t⟩
theorem c2062tll_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tll.values = true := by
  decide +kernel
theorem c2062tlr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tlr.values = true := by
  decide +kernel
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24220211502) c2062tll c2062tlr (by decide +kernel) c2062tll_closed c2062tlr_closed
theorem c2062trl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trl.values = true := by
  decide +kernel
theorem c2062trr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trr.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775511939275) c2062trl c2062trr (by decide +kernel) c2062trl_closed c2062trr_closed
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 22990244477
noncomputable def c2063tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbca8009e6c6f2a00279b0ad6ceefe44000b3bbf910056ceefe446b5b3bbf910056a6efe442b5a9bbf91000280cfe4400000000600002800050c000a9bbf911ad6a6efe44
noncomputable def c2063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56ddf16f12b5b77c5bc5ade027bae1017809eeb84ade027bae1000b77c5bc405e013bae12b7804eeb8400019f12816f2a004f9b00000003281000177c4a05ade013bae1
noncomputable def c2063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 810272505452) c2063tll c2063tlr
noncomputable def c2063trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf89700013bbe25f95e0000c4e2b7809df0f9ade0277c3eaf30000120cade0137c3e6b7804df0f805e0006c3e01540000c0b95e0000c26017804df0f805e0277c3e
noncomputable def c2063trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bca81377f3000a09ddfcc05e0013be36f30004f77f95e0009be32f2a04ddfccbcc0009ddf6f30002777cade26ef8d7000a0019eac05e26ef8d76b789bbe35cbcc0013ddf
noncomputable def c2063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 810675079579) c2063trl c2063trr
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844384306929) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x277026e004e777a6ef019e00240030000), (unpackWindows 11 3 5 0x1caf1ade15bc0178de54bcab5ad2b5a02b40028000), c2063t⟩
theorem c2063tll_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tll.values = true := by
  decide +kernel
theorem c2063tlr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tlr.values = true := by
  decide +kernel
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 810272505452) c2063tll c2063tlr (by decide +kernel) c2063tll_closed c2063tlr_closed
theorem c2063trl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trl.values = true := by
  decide +kernel
theorem c2063trr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trr.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 810675079579) c2063trl c2063trr (by decide +kernel) c2063trl_closed c2063trr_closed
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844384306929) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 23003044477
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcc02c038c3303c43f100c0c0c3333002
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 23006244477
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00b00e30cc0f100c0c0c33303f1
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 23022244477
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1003c403f10cfc4f0cc000c0300c0c333f0cc
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fc00ff303fc303330008c03ef00fb3033
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 23035044477
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf330cff33e330b03e30cf3020fc700233300303030f0c03c70c2
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 23038244477
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fcc0ff30cf0fecff8cf3c0080f10fc4ccc00c0c0c3f3303e
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 24257444477
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc3f30ccf3c230ccf33c30b002cc08f0c00c0c0c03c43c2
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 1038588477
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0c800ec0380cdcfc4ff1ffc70cd
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 542588477
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10334c0c00c0c30f0c00f1
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c00e00cb03230cb00e
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 1182588477
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc00e00cccf203cb0f2f3cb0cdc3c40cdf03003030c0c0c03c7032
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 574588477
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c0c303cc3cf0
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd3f340cd3f300f1c3c70cd
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2073tll c2073tlr
noncomputable def c2073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2ccc8f32c3c803e
noncomputable def c2073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c30ffb3fe030ccc3
noncomputable def c2073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2073trl c2073trr
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073trl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073trl.values = true := by
  decide +kernel
theorem c2073trr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073trr.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2073trl c2073trr (by decide +kernel) c2073trl_closed c2073trr_closed
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 12673796477
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cccf203cb0f2f3cb0cdc3c40cdf03003030c0c0c03c7032
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 20488196477
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337032c03bff10fc73f13fc40cd
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 24705796477
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0cfc0cc33330f003f303c8ccf203334cccd300c8c0c3
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 1812477
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30300ccc0303330000c3303000cc33330
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c032303c80ccd003c40cf130334cccd
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 78628477
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c300038c0320ccc80f0e3033400cc003c4f0f0000c330300c03033cd
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 142628477
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03c70f10034ff0ffc0cf000c0c30f3c0c0c
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cf320c3b30ec0c8332cf34fcd00cb332
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 398628477
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2abb5b6d550aae80035547aba000d550aaeeeb6dc87aba3adb7200006eb6dc87abbbadb7200000eb6dc857543afb6c15d56ebedb0000a000143000000001802a8e0000601eae8000180575400236c0aae8eb6dc8
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7abb5f6dea5eae811b7a92abb5f6dea40550003c1d0000000ca0400056db2812aba046dea55d78ebe56c000a3ad95b0002eeb656cebe35b6eb800588003ae0ebe2000eb80058d6dbae0575e00215b15d7eebe56c
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2108517365076) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aba3ae24f8002db788aa575f6de22a800280788aa0001bae245baf50000ea2575e01e22a95d5000060eebd55b6f1d40550000382ebd4000f1d55d78075c45000b6dd71155d7db75c4501555b6f1d40000eb8916
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15d95b75b63576401d6d8c0095b75b63ea996dd7d6faa60000403ea9801d7d6c0090075b63ebd401d7be95d50eb666e5755bad99b80550075eda2abbbae24f9eaeeeb893e01556dd7b6baf55b75efa
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2108441725246) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671571013) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x375f0ebeadb7bad875b5b7500ea00200018000), (unpackWindows 8 3 5 0x7aba55755d7abaaebd402a80028000), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2108517365076) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2108441725246) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671571013) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 590628477
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0cd0c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30300c0f0e0000c0f0333cc8cc320ccc83fcd0cf34cfcd300c83f32
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 782628477
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc3c4c3103c4c0dffc3cf03fc3c3000c0c3033c0c0c
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3cc3b00e0c380333cc8332ccc8fcd0f373cdc0c800e
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 1230628477
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3300c8333203c3800f130334f0f0000c330300c03033cd
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 158628477
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c0c303cc3cf0
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1cfc43313f30031c0c7331
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2ccc8f32c3cb0320f373cd3f34332
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f003300f3ce0c3b30ec338003
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 222628477
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c0c303cc3cf0
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f370f13330fcc03c40cd
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2085tll c2085tlr
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f003300f3cecc3b0ce000f00ec3cb3f2ccc8032c0c83323cc830e
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 414628477
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0c3cfc33ff03ffc0f0f03f3c33c30000c33030cfcc333f0
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c030ccc8cf320fcc83fcd300c833cd30334cccd33f34cc32
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 478628477
noncomputable def c2087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f1003700dc0c4c313330fcc00c40f1
noncomputable def c2087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2087tll c2087tlr
noncomputable def c2087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3323f3403233343cdcf37032
noncomputable def c2087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c003c00cc03cc3b0cecfcb00e0c3b3ce
noncomputable def c2087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2087trl c2087trr
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2087t⟩
theorem c2087tll_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tll.values = true := by
  decide +kernel
theorem c2087tlr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tlr.values = true := by
  decide +kernel
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2087tll c2087tlr (by decide +kernel) c2087tll_closed c2087tlr_closed
theorem c2087trl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087trl.values = true := by
  decide +kernel
theorem c2087trr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087trr.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2087trl c2087trr (by decide +kernel) c2087trl_closed c2087trr_closed
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 542628477
noncomputable def c2088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03370cd33340f13c30ccc3f330f1
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2088tll c2088tlr
noncomputable def c2088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2ccc8f32c3c8c323f34032c0c8332
noncomputable def c2088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000f003300f0cec03830ecc3b3ce
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2088t⟩
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tll.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tlr.values = true := by
  decide +kernel
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088trl.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088trr.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 606628477
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c003c4fff03cfc33ff00c030f0f03f3c33c30000c33030cfcc333f0
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0333cc83f3203c38c032330c8cfcd3333433cd0ff343332
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 734628477
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340f13c30ccc3f330f1
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc8f32c3c8332cf34fcdc0cb332
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf03330cf3ce0c3b30ec338033
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 798628477
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc330ccc80f0e0ff34c0cd0cf34c0320fcc4fff00c030f0f0000c330303cfc000f1
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 862628477
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc330fcc80f0e300c833cd0ff343332003c4fff00c030f0f0000c330303cfc0c0cd
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 1054628477
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03c3c0fcf0ccfc33f30000c33030cf0c000f0
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd0f33000f100fc400cc3ffc0300c0f03030cc
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe0ccc8cf320fcc8c0320cf34cfcd0ff34cc32
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cccf0e03038cc0e03c380033
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 1118628477
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0c3cfc33ff03ffc0f0f03f3c33c30000c33030cfcc333f0
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c330ccc8cf320fcc83fcd300c833cd30334cccd33f34cc32
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 1182628477
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c003c4fff03cfc33ff00c030f0f03f3c33c30000c33030cfcc333f0
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c3333cc83f32003c8c032330c8cfcd3333433cd0ff343332
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 1246628477
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0cd0c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0c330fcc80f0e003cccc320ccc83fcd0cf34cfcd300c8cf32
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 110628477
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f13033400f130333c0ccc03c7f0f00c0333030000c0c0303c3c0f00c
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c33cf0c3f3e03cfb0f3e0c00c33323ccc8c0320cf34f3cdf00cb003e
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3c3f0cc00), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 174628477
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3370f130300f1c037cf03fc3c3000c0c3033c3ff0
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33cc833eccf8c320cc8fcd0f373cdc0cb332
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 750628477
noncomputable def c2099tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4f00c3c333f0cc3c3c3f0f0000c330303c0c0300c
noncomputable def c2099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccbf3cd300cbc0320cf3733cdf033430cdcc334f3cd
noncomputable def c2099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2099tll c2099tlr
noncomputable def c2099trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf80f3e33cfbcf3e00cf8c33e3cccbf332f00fbc33e
noncomputable def c2099trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfcc30f33fcfbff3ecc0cf30f3
noncomputable def c2099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c2099trl c2099trr
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2099t⟩
theorem c2099tll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tll.values = true := by
  decide +kernel
theorem c2099tlr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlr.values = true := by
  decide +kernel
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2099tll c2099tlr (by decide +kernel) c2099tll_closed c2099tlr_closed
theorem c2099trl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trl.values = true := by
  decide +kernel
theorem c2099trr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trr.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c2099trl c2099trr (by decide +kernel) c2099trl_closed c2099trr_closed
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 814628477
noncomputable def c2100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313fc3ff03030cf000c0c30f0c3cf0
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cdc3c7c0d0334ccd
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2100tll c2100tlr
noncomputable def c2100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbf3230fb332ff370320cc8f32
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33ccf8f3efcf8cf3
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tll.values = true := by
  decide +kernel
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trl.values = true := by
  decide +kernel
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 126628477
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c003300c3033cf03fc0f3000c0c3033c3ff0
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cd0f333cc03330cc3330fcc
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3c83f2cfcb3323ccb0323f340320cc80f2
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 190628477
noncomputable def c2102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33430dcc340cdc3c400d3330fcc03c700d
noncomputable def c2102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2102tll c2102tlr
noncomputable def c2102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc8f3200cb0320f373cd3f34c32
noncomputable def c2102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030f0c3330f0fec0f833eccfb3fe
noncomputable def c2102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2102trl c2102trr
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2102t⟩
theorem c2102tll_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tll.values = true := by
  decide +kernel
theorem c2102tlr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tlr.values = true := by
  decide +kernel
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2102tll c2102tlr (by decide +kernel) c2102tll_closed c2102tlr_closed
theorem c2102trl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102trl.values = true := by
  decide +kernel
theorem c2102trr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102trr.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2102trl c2102trr (by decide +kernel) c2102trl_closed c2102trr_closed
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 254628477
noncomputable def c2103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c0c303cc3cf0
noncomputable def c2103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f370f13330fcc03c40cd
noncomputable def c2103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2103tll c2103tlr
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f0c3330f3feccfb0fe030f03ecfc803e3ccb0320ccb332c3c833e
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2103t⟩
theorem c2103tll_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tll.values = true := by
  decide +kernel
theorem c2103tlr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tlr.values = true := by
  decide +kernel
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2103tll c2103tlr (by decide +kernel) c2103tll_closed c2103tlr_closed
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 446628477
noncomputable def c2104tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x14a8c00d7720540000055dc5482832381a8c0000020348e06a35dc7d280d00000017715203000000000000000c00014a1c0000003006a38070000000c00000014000000a0c
noncomputable def c2104tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8e08e07d23526992382380000d49a6414a8e07d2352699208e065c7d23ca5c2a3819000003297208e06400000ca5c2a381971f48f297052a380000d49a64
noncomputable def c2104tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5815120462028884) c2104tlll c2104tllr
noncomputable def c2104tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x31404014a8d771f48f806a38235dc7d23e01a8e08c00d77207c81a8d10000035dc0000545c7d23d77081a8d171f48f5dc1a8e08d23d77207c
noncomputable def c2104tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x81a8e071f48f7236381a8df48f5dc4500014a71f48f7236381a8c00035dc4500014a000003707606a38000000dc1d0000050000d77114000015f48f5dc45
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 121676809473) c2104tlrl c2104tlrr
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 92633854695280) c2104tll c2104tlr
noncomputable def c2104trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x57d23dc44a8000528f5dc563220000050000dc44a800000123d77151681a8e00000001c0a381928000000d0e0000000035dc545800052835dc56322
noncomputable def c2104trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8e08e00000d765ca06a380f5dc7e34a14a8e00000d765ca08e069c7d23634a2a381a00000d8d2a08e06800003634a2a381a71f48d8d2a06a38035dc7e34a
noncomputable def c2104trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2558487242472721726) c2104trll c2104trlr
noncomputable def c2104trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0xd7715200ca8e06923d771f8e82381a48f5dc7e38a8e06800d771f8e8e08e07d23d765ca381a8c0003711828e06a37d23dc460a08e06800d771f8e
noncomputable def c2104trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8e08e03d771f49ae38238035dc7d26b14a8e03d771f49ae08e065c7d23522b2a381900000d48ae08e06400003522b2a381971f48d48ac52a38035dc7d26b
noncomputable def c2104trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 65997719555) c2104trrl c2104trrr
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372171626230700402) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90709709293314) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x3d771f0d771f48f5dc0035dc7d23d70000d73d77150d77155dc7d271f48f71f48d00000d5dc548000003000000), (unpackWindows 13 4 6 0x6a38238e06a30052a38e08e081a8e014a8e082381a2a381a8238192a381900014a000005000000), c2104t⟩
theorem c2104tlll_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tlll.values = true := by
  decide +kernel
theorem c2104tllr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tllr.values = true := by
  decide +kernel
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5815120462028884) c2104tlll c2104tllr (by decide +kernel) c2104tlll_closed c2104tllr_closed
theorem c2104tlrl_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tlrl.values = true := by
  decide +kernel
theorem c2104tlrr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tlrr.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 121676809473) c2104tlrl c2104tlrr (by decide +kernel) c2104tlrl_closed c2104tlrr_closed
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 92633854695280) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trll_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104trll.values = true := by
  decide +kernel
theorem c2104trlr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104trlr.values = true := by
  decide +kernel
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2558487242472721726) c2104trll c2104trlr (by decide +kernel) c2104trll_closed c2104trlr_closed
theorem c2104trrl_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104trrl.values = true := by
  decide +kernel
theorem c2104trrr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104trrr.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 65997719555) c2104trrl c2104trrr (by decide +kernel) c2104trrl_closed c2104trrr_closed
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372171626230700402) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 3) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90709709293314) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 510628477
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f10c3730dccc4f313330fcc0cc40f1
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3323f3403233343cdcf37032
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3c30ccc3ccfb0fecfcb03e0cfb3fe
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 574628477
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf340cdc3340f13330fccc3c4c0c3fc3ff033c003030c0f30f3c0f0c
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f0c3330f3feccfb0fe030f03ec3cb3f2ccc8fcdc0c83323cc833e
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 638628477
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4300c0f0333ff0ccfc0f3f03ffc33cf0cc3c0f0f0cccc00030cc0c33c30cfcc0fcf0
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0c0300c0c0f3e33cc83f320000cc332300c8cc3233f34cccd30f3433cd0ff343332
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
