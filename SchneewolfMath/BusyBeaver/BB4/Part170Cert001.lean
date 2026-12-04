import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c53M : Machine 4 := unpackMachine4 1422053217
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f1c0fc4c3f1f03c700f1303c403f1c00c4c0f0f03c000f0000c30030c03c000f1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3000cc00f3c33830cecc33bf0ce0c03b003d0c00bf3f1ccfc4f3f1000f7300e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 2702053217
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f10cfc703f1c03c403f130fc7c0f0c00c700f0000c000f0303c000f1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff0cecc338f0ce3000c30020c038003d3cfc7f3f1c00f430ce
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 5262053217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc433f1c0fc700f100fc4c3f1c00c7c0f0000c700f0000c000f0303c000f1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00fc000cf0cefc338c0030c33830020c038003d3cfc7f3f1c00f730ce
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 21902053217
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4c0f0000c000f0c03c3c0f0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c3f1f0fc403f1cc3c4f0f1fc3c703f1
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c56tll c56tlr
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ffc003300fff0cecc338f0ce3000ff00e0c038f00ec00f4f3f1fcfc4003d0c00830ce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 142061217
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b003c0f4c023038cf1f3c40f100c0031c3c403d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1422069217
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c73313cc403100c033003c0331
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b33d3cf703d0fc73f100f433d
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c58tll c58tlr
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3f0c3c00f303003f0ce3c380cef3080c2c308cc23038cce
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14222069217
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc43f3103cc4c3310ccc70f3100cc43ff0c00c43cf0000c030f00cfc30331
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff40ffd0fcf70f3d33cf403fd0ccf7033d30cf7003dc03c4003d00cf40f3d
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30833c20f30b0cc23330b3cc23c30830c2cc30b00c20c00800c2303080cc2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cff0cce0c0380cce3000c3fc2cff0b0fc23cf080fc233f08ffc2
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 142077217
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc3303b003030c03dc0f40f100c0031c3c4c02
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 7822245217
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1cc3c700f1303c7c0f1f00c30031000c30030300c000f1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003cc003f000c000fcc038f00efc3c430020c03bf00e
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 9102293217
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e9cc50e520a0000c08002800050e2aa12d6b2e4002cb4eaa92aa06d6b2e40556a4ebc10154033ae8400039832810001ad39854aa400002810000000060000069cc1800000000ca040029b4eaa9
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa84b527670155a969d7caa81b52767000b2d69d5c0556b4e833000a6d69d5c05500da75f0154000100d50c80da96a5433a96a5a805a80dad3a2aae6d4b4e8aabcb52d3a016ba96b4e8aa40006717
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231476026) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x25ad1b5ad4b4036a5a91b52d69da7300030000), (unpackWindows 5 3 5 0x1550015455200028000), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231476026) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 9102373217
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x520a0000c08002800050e0154033aa840029ace9a9000b67426a400039a32810000eb39a54aa400002810000000060000059cd1800000000ca040005ace695
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ad674f01540359d5c0553ace83701556b3a0dc002d9d674f01676b3ad0805500004032aaa001ace805980d6b3a0166eb3ad08aa40006717
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765252878) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x35ad675806b5ace759d67340030000), (unpackWindows 4 3 5 0x15455200028000), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765252878) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14222293217
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c330f0cc300310c0c00330000c0c030f00c30330
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1c33c4ccf1f33c7f0f10c3c730f13c3c40cf1
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e0c008300e3c03800cd3f3c7fcf1c003700cd
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f3030fc0c3000fcc003ccc38f30efcc3bc003
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14222309217
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c403310ffc033f0ccfc33ff00f3c030f0cc3c03330000c030300fcc33cf0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd03f370fcdc0f370ccd00f34c3cdc033700f100334cf3103cc70f31003c40ccd
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc2ccf083fc2cf30b30c20f30833c20fc0b0f0233c08c30200c0b030203c0830c2
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f03cff0f3fc0cff0c3f00cfcc33fc00fc3c03000ff0c033000c0c033300c0c3f
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14222317217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3c0c03f0c0cc0ec00f303c3370f1033403100c0c3003c4c02
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 14222381217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c3000c70f1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff00300fcccec3f4c02303bcce
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14222397217
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3f0c03f0f0cc0ec00f3c3c3f70f103f403100c0c3003c4c02
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 20622261217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cf000c70f000c00f033c00f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec00ffcd300b3cdc3343cd3f34c0e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 20622269217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cf000c70f000c00f033c00f1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec00cc0e033bfcdcf34fcd300b0ce
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 20622277217
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f100c40f10fc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc00c03f03fcfce333bcce300b3cd3f37fcd303bfce
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 20622301217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x299f7aa9000199b1854000433361500013630a0400000032810001078ca04000666c281000b38666a005a80d99a8000ac8666a00004e0f18000000000600000320f1800154033ee80aa40000281
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x556670cbf2d54001b2fc0554d90cbf00013641e5c05500004032a900019e5c0006670797000b0cce0c8002e66c832000a6cce0c8002b20f50e520a0000c08002800050e000b383d43805a80cf55e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699610709) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e19643203661999b33cce13642707b20f019f99b00030000), (unpackWindows 5 3 5 0xb5015455200028000), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699610709) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 20622309217
noncomputable def c73tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf03f3c0ccf0033c30cf00f3c030f0cc3c300f0000c000f0303c0f0f0
noncomputable def c73tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf100fc400f1c3cc4cf31c03c7033130cc4cc31300c70c3100cc40f31
noncomputable def c73tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c73tlll c73tllr
noncomputable def c73tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cdc0f340ccd0033700cdc33370c0dc0c3733f130fc433f1c00370f0d
noncomputable def c73tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3302ccc0b0302cf008030230c0b300233008c0020cf3733cd0c0083c02
noncomputable def c73tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c73tlrl c73tlrr
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c73tll c73tlr
noncomputable def c73trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0e0cc3b33c2cf30833c20c03830c2cc3083f02c3c08cf02cfc083cc2
noncomputable def c73trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030300cc003cf338fcce0c00f30ce3c3383f0ec3c38cf0e0c3383cce
noncomputable def c73trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c73trll c73trlr
noncomputable def c73trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003f300fcc3c300f0f03c3000fccf033030f3c033300c3c0330c0cccc3
noncomputable def c73trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cffcf3ff0cfc0f3fc3cfc033fc0cfccc3f030ff0c3ff30fcc33f
noncomputable def c73trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c73trrl c73trrr
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c73t⟩
theorem c73tlll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlll.values = true := by
  decide +kernel
theorem c73tllr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tllr.values = true := by
  decide +kernel
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c73tlll c73tllr (by decide +kernel) c73tlll_closed c73tllr_closed
theorem c73tlrl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlrl.values = true := by
  decide +kernel
theorem c73tlrr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlrr.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c73tlrl c73tlrr (by decide +kernel) c73tlrl_closed c73tlrr_closed
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trll.values = true := by
  decide +kernel
theorem c73trlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trlr.values = true := by
  decide +kernel
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c73trll c73trlr (by decide +kernel) c73trll_closed c73trlr_closed
theorem c73trrl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trrl.values = true := by
  decide +kernel
theorem c73trrr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trrr.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c73trrl c73trrr (by decide +kernel) c73trrl_closed c73trrr_closed
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 20622317217
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c33cf0033c30cf0333c030f0cc3c300f0000c000f0303c0f0f0
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cd30f3433f1ccfc403cd00fc703f1c00c400f1c03c4c3f1
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00303c0c3ccecf338fcce0c33b30ceccf3430020c038f0ce
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ff3cffc03f03cff0f3f000ff003f33c0c3f03cfc0cc03f
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200451) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200451) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 20622349217
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f133c3cf000c00f0c3c0031
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef33b003fff4c020ff73fd3ff4c0e
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 20622381217
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ffc3cf03fc30f000c00f033c0031
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff00fffcec00f03ff338c0e333bffdcff4ffd3008fce
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 20622389217
noncomputable def c77tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf00f3c0f0f0033c30cf0303c030f0000c000f0c03c330f0
noncomputable def c77tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0c00c4cff00ffc33ff03cfc00ff03f3c033f0ccfc30ff0
noncomputable def c77tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c77tlll c77tllr
noncomputable def c77tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc40ff1c3fc4cff130fc433f1c03c403f1c0fc733f1
noncomputable def c77tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008cffd0fff73ffdccff40ffdc0ff4c3fd0cff70ffd
noncomputable def c77tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c77tlrl c77tlrr
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c77tll c77tlr
noncomputable def c77trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cce3f33b30ce3c3383ccecff08300ec3f08cfc20ff0830ce
noncomputable def c77trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3c0f3fce3ff38c003c3f38cfceccf38f3ce03f383fce
noncomputable def c77trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c77trll c77trlr
noncomputable def c77trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3f303fc0f3fc3cfccf3fc00fcc03f0fc0f3f03000ffc03f
noncomputable def c77trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff333ffccff00fffc3ff
noncomputable def c77trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c77trrl c77trrr
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c77t⟩
theorem c77tlll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlll.values = true := by
  decide +kernel
theorem c77tllr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tllr.values = true := by
  decide +kernel
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c77tlll c77tllr (by decide +kernel) c77tlll_closed c77tllr_closed
theorem c77tlrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrl.values = true := by
  decide +kernel
theorem c77tlrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrr.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c77tlrl c77tlrr (by decide +kernel) c77tlrl_closed c77tlrr_closed
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trll.values = true := by
  decide +kernel
theorem c77trlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trlr.values = true := by
  decide +kernel
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c77trll c77trlr (by decide +kernel) c77trll_closed c77trlr_closed
theorem c77trrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrl.values = true := by
  decide +kernel
theorem c77trrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrr.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c77trrl c77trrr (by decide +kernel) c77trrl_closed c77trrr_closed
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 20622397217
noncomputable def c78tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc330f03c3c0c0f0000c000f0c03c030f0
noncomputable def c78tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c73ff03ffc0cff03cfc00ff0c3fc03ff0
noncomputable def c78tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c78tlll c78tllr
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccff4c3fd0cff403fd0ffc73ff1c0ff70ff1ccfc40ff130fc700f100fc703f10cfc4cff1
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000f3fce3ff38f3ce0cf3b33ce0ff3b30ce0c03830cecfff70ffd33ff43ffd0c008f0ce
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fff0fff33fffc3fff03fcc3ff03fffc03fc00fcc03fcff0f0fc333f0c3fc3000fcc0ff
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c78t⟩
theorem c78tlll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlll.values = true := by
  decide +kernel
theorem c78tllr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tllr.values = true := by
  decide +kernel
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c78tlll c78tllr (by decide +kernel) c78tlll_closed c78tllr_closed
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 21902245217
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f303bc0ec00ccf1f3c40f100c0031c3c4c02
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 23182245217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c20c00800c2c030b00f1000c30031003c4c0f1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f0cc0f3303000ff0303cc038c00300c0cc303
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 24462253217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30f003030ccc3300800dc0340f100c0031c3c4c0e
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 24462293217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c4000dcc3c7c0f10c3c4f0f1c03c70031003c4c030000c30030f00c0c0f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00fcc0c30030f00c3f030ff00e3000f300e0c008300e3c03bc003
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 20622597217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334ff1ffc43f103c70f1cfc7ff0cfc0ff0f3c0030f0c0cf00fc0031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3b00303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 142613257
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00f0f13334c32cc3003100c3c300c300f1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 142613277
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14e21a45a45215388003692142125c00da44a0849700000a0c0000000000c008147000003005ca1c00000c00538800369214
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x615391691848525ca0000da1d005391691848400000000c5013a138368c7d8053880000050154e2000001404e2050000da1d
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373320320454984) c85tll c85tlr
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3a138369161ad854e0000080385d3800da60cce85d0da30e7e54e85a45a3918e2120000d76a005380000200ce61500000e0e4972800001c08000500000e0e74e60000355a553a168c7dd3984e6000da3114e2120da45a5d3881400001c0853a169168e46
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91952712768825) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x6916800da0da44368c0000c0000), (unpackWindows 17 3 6 0x153a114e84e85d74e60849739854e2123a13a174e61538014e49729538814e20e205000140000), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373320320454984) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91952712768825) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 142613297
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0c00c40f10c3330c00c3030f0c0f0c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30fc0ec00c0c3f334c32f3c400d3334c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 142613337
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1482800391d000b275eaa4aa400002818a900000a0400000032818a9001c9c500550e4eba00000000060105380001802a9001c9c519150e4eba0
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d5401c98ec05500004036454000100cb55007263b5322000143805a8e4e55eaa98000e3254828000382000a000143991a8e4e55e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428288273065) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439380018000), (unpackWindows 13 3 5 0x3235016aa646aa646aa2d54c8a805545482a90a4140028000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428288273065) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 142613357
noncomputable def c88tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x68f64328a2970531a5ca7123c68f6400032971a3d900328a5c14c2000dc4850531a0ca7123c0000000000c0081470000030000001c4940c00531a28a7123c
noncomputable def c88tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x68f64a5d72971a3d928a5ca5c68f6572972971a3d90d75ca5c68f6575ca2971a3d90035ca5c68f65728a2971a3d90d728a5c68f64a5ca2971a3d90ca5ca5c
noncomputable def c88tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461628061682268) c88tlll c88tllr
noncomputable def c88tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15f4432975dc0c851297297703214575ca5dc057d10035d77032144a28a5dc0c8515ca297703214400035dc0c8510032977032144328a5dc0c8510d729770
noncomputable def c88tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc5010053035dc4a10014c2977128414c200000140457d15d75d77015f4572975dc057d10d75d77015f44a5d75dc000055d77127c
noncomputable def c88tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96555841738608) c88tlrl c88tlrr
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461628947941980) c88tll c88tlr
noncomputable def c88trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x57ca5d77114532128a5dc4514c8572977114015f0d75dc450001577127cc453210035dc450000177125054c2050000dc1d005303712848453210ca5dc45
noncomputable def c88trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc68f29729c6531a3ca28a7194c68f5ca29c6531a3c35ca7194c68f00329c6514c6835dc3d24531a29770f4914c6975dc3d24c68f0ca29c65
noncomputable def c88trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1509101526085) c88trll c88trlr
noncomputable def c88trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x57ca5dc4528532128a7114a14c85729c4528015f0d77114a00015c494303853210037114a00530a71285a4c20500000702000140000303853210ca7114a
noncomputable def c88trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14c5dc49a5331a3ca5d765c8c68f5d75d972005300000200cc68f5ca5d97231a3c00d765c8c68f0ca5d97231a3ca29765c8c68f0d75d972
noncomputable def c88trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1509101605194) c88trrl c88trrr
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218319050415205) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1228981505) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 6 0x175dc2977035dc5ca70a29c0ca7000dc5d75ca5d70d75d729728a5c32970035dc4945dc4975ca2972835ca5ca28a28a0ca2800ca0000c0000), (unpackWindows 9 3 6 0x53210057c531a31a3c014c14c20c205000140000), c88t⟩
theorem c88tlll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlll.values = true := by
  decide +kernel
theorem c88tllr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tllr.values = true := by
  decide +kernel
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461628061682268) c88tlll c88tllr (by decide +kernel) c88tlll_closed c88tllr_closed
theorem c88tlrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrl.values = true := by
  decide +kernel
theorem c88tlrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrr.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96555841738608) c88tlrl c88tlrr (by decide +kernel) c88tlrl_closed c88tlrr_closed
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461628947941980) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trll.values = true := by
  decide +kernel
theorem c88trlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trlr.values = true := by
  decide +kernel
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1509101526085) c88trll c88trlr (by decide +kernel) c88trll_closed c88trlr_closed
theorem c88trrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrl.values = true := by
  decide +kernel
theorem c88trrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrr.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1509101605194) c88trrl c88trrr (by decide +kernel) c88trrl_closed c88trrr_closed
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218319050415205) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1228981505) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
