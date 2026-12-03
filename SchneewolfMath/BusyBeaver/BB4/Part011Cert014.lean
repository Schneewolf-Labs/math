import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c403M : Machine 4 := unpackMachine4 2049889487
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf303ccc00f3000cc03c303f0c03330030c030303c0c0cc0000000f000030000030330c0
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c007fcfc000073cfcf33f03cfc3f3f00cfc3c3f3f0fc0ccf3fcc00c0f3303ccccf0ccfc
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf7333d3ccf7c33d00cf4c33d0ccf7c03d000f4c03d3cc0403010cc073301fcc07f03d
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30fccc3cf30ffc03cf0f33f3cc330ff33c80cf2333c8c0f2f00c800f2f03c8f033
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4609889487
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff300303ccf3000cc00f300fcc03c30030c0cc303300000000300000303f0c0
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1fc004fcfc0f3f33cfcff3f00cfc333f0f0fc0ccf3333cfc3f3ccfc
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32f00c8f33d0ccf7333dfccf4033d30cf7c03d000f4c03dfc0f7c33d
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f3f3cff00fccc3fccf23c0cc0cf2303cbc0f2333c8f0f3
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 5889889487
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cff300303ccf3000cc00f300fcc03c30030c0cc303300000000300000303f0c0
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3dfc004030100004fcfcff3f330010f3f0ccfcf33f3f0fcf03f0f0fc033f33cfc
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2f00c800f2000c8f33dfccf4c0320ccf4c33df0cf7f03df00f7303d00cf7333d
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3f300ffc03f330ff33ccf0f3333ccc0f3f00ccf033f03ccfcf3
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 9729889487
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3fc4be1b6cc0113986db33fc4c2949bc9ff90a3ee90044c2949bc0112f86db3000000598104cd60166040044800010000000000401643800010000014a3e040002428fba4
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44be147b5ff12f851ed48998b30dad9ac8000b2740020002ca5e2662cc36b40000002201000147c080533fd28f8700112000a793fc480029e44cd600008040000b30201
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4382181668556) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200594c29ff80165308002528f4c29ac80000e08002000048a9ff94a3d30a7fe42947dd226747c37f533f8b30e51ff139851ed533fd1f0e5100090a51f77899d1f0dfd
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8968b30a6fe25a2cc29bc896d1f0a6f22679853f4f899e614fd3e25b47c29bffcbe614a3f2266f853f4ffcbbe14a3fe266000162c04bbe14a3f012f98528ff899be14fd3
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590960657803) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18494867381) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5985299851f0a0b30a3e14a3c0010000), (unpackWindows 10 3 5 0x133fcffce26644cd335ff89011335900020000), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4382181668556) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590960657803) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18494867381) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
