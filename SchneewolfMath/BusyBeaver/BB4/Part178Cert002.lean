import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c90M : Machine 4 := unpackMachine4 21934637217
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc337fcf1f003430cd003c40cf1000c0f030f00c4fcf1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f3c30ff0c300cfcf0030c0f8333efccfbf003
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 24494677217
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03cff7cfd0ff4c32c3f70f103f703100c3c3003c4cfd
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fffc3cf0cfc330ff0ff
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 174693237
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf300cc00c3c3000330cc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f8cfdc0c40f1c3c7cfd
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 174693337
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c7c0fdf00c40fccf3f3000f100f30f3f03ffc00f30000c0f0303fcc3c3cc
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0cffc30fcfb30320c0f8f0030fff7c3fdf3ff43cfdcc3f7ccfdcf3f73ffd
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 174693357
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15a01c21300004dd57145dda000e1300003a137140000000060105380001802ad001cdc500004213714
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x109b8a04ab400002810000000ca04056c26e854015a3842130056ba1084c015b08421300558e1375c
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23301261388) c94tll c94tlr
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x156000100c002c2136ba000b3755ae80028e136ba000a0001638abb80736ba000ae84dae8002c2109b5000a38426d4002ba109b52aee01c26d5682800399d015639bae84002c26eaad000b37426d56828000382
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61530753) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4dd58426e84c70980738420e8407084dd000e109b80018000), (unpackWindows 6 3 5 0xabb80ab2ad0b4140028000), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23301261388) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61530753) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 174693437
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f8cfdc0c40f1c3c7cfd
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 174693457
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03f3f70f133f4c32c0c4ffcfff03fc00c3c30cff00f1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 2734701217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff00cffefffbc0f33f8c3ef0fbffdcff4ffd30cbcfe
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 4014701217
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c0c30f0c00f1
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfecffb0fe30cb03e30f8cfe
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 5294701217
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c3c3000c40f1
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c99tll c99tlr
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00fc00fc03fff8cfef3f8ffe000f00f
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 9134701217
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156d5a5400042ad2812ad001cda5400000032810000000060105380001802ad00000a0400036ad281
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad842af4002d5b0abd000a3842af4002c2adaad00010855a55682800399d015639b6e84abb8070abd
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56710805) c100tll c100tlr
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15f084215c0578e10857015ed84215c05780708575dde000e13c057c2ad857015f56c215c002c2157b6000a3855ed8002b6157b62aee01cded80558e156dd5a0a0000e08002800058e000b56d5ed80558000403
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740362941) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x42156c2a3856ada80738420d84070855b000e10ab40018000), (unpackWindows 6 3 5 0xabb80ab2ad0b4140028000), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56710805) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740362941) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 10414701217
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c3c30c0c70f1
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff1c0f4cfd
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c101tll c101tlr
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33fcc3fffbc03ff0fcfefcf8cfef0fbffd30c8c3e3cf8ffe
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 11694701217
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32812ad001d5a551dfef7bdc8477e3def7211dfdb7bdc82ad00000a051df8003dc8477e01ef7211df8e56db8000000006010538000180477fb95b6e11dfcadbdc8
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8edb7bafd023bbdeebf408ecadbafd0011bdd5bd408e807bafd023a3deebf40046e56eb900103dd5bd400459d6eb901563ab72840006eadca10010395bae40045b756f5
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859330205) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ace40300012b3900c08eef72fda023a3dcbf6808edb72fda0156000100c00cef758b6023b2b3bf6800c8f758b6000a0001638abc80758b600336dd62d808e8072fda
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558e567670001b959d9c198db7b95706632b6e55c1988f7b9570663bdee55c00cef72b475e62000e55c00c8f72b47000b2b3acbcabc8072b4700336dcad1c198807b957
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94201623) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859316098) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1bdeedbd8f7b95b601ef72b0e56b3adbdd6dba8f7500ebbdcadb90f7200e52b380018000), (unpackWindows 9 3 5 0x11d2af2006405595680010b4140028000), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859330205) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94201623) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859316098) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 15534701217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f4ff1ffc4cfd0fc40f1c3c703100c3c30f0c73f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc033ffbffef0fcc3e33f8c323ff7ffdf0cbcfe
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 16814701217
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd3fc7ff1f3f70f10fc703100c3c3003c73f1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc033ffbffef0ffc3e33fbc32fff4c3230fbcfe
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 18094701217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd3fc7ff133f70f10fc703100c3c3003c73f1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0fccfef3f8c323ff7ffd30f8ffe
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 21934701217
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd3fc7ff133f70f10fc703100c3c3003c73f1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0fccfef3f8c323ff7ffd30f8ffe
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 23214701217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd3fc7ff133f70f10fc703100c3c3003c73f1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0fccfef3f8c323ff7ffd30f8ffe
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 24494701217
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c3c30c0c70f1
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0fc030f0cffe30f8cfef3fbffe
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcffff0fc3f33fc3ff
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 4014709217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33f7cfd30c80f100c3c30c0c70f1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333fffe0ffb3fe3ff8c03
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 5294709217
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00f00f333fffe0ffb3fe3ff8003
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 15534709217
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbc3d33f7cfdf0c40f100c3c30c0c70f1
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffcff8ffe33fbcfe0ffbffe
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 16814709217
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcffef0f83fecffbffe
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 18094709217
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffe0ffb3fe3ffbc03
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 23214709217
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fcffe0ffb3fefff8c3233f7cfd03c4030f0c3031c3c4c3e
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 4014717217
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303c3cfcf3f3c33f0fc0303fb0fe0f0ffc3
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 5294717217
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf000fc03003f0cf
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 7854717217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f40cf1f03f430fd3fcc3c031000c0f03003cc000f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3c00cf3c300f3c303e0f3f73cfdcc0c83f3e
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 10414717217
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ccf8f3efcf8c3eccc8f32fcc833e
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cfc3f30c3c3cf0ffc3
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 11694717217
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c8303e0c3f730fd0c0c800f100fc40031000c0f030f00c7c3f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc3cf0c03f300f3c03cff030003cf003cc3f8000303c0fc00f
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 16814717217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c30c0c70f1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef00c3ff
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18094717217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 21934717217
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c3c30c0c70f1
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c122tll c122tlr
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffff0fc3f0fff3c3f00c3c33ff8c3e33fbcfefff8fc3
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 175413257
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0330cbcf10034c3ec3c703103c40cc00c3030c330cf1
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 7855365297
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00c00f30fbcf130cbc3ec3c703103c40cc00c3030c330cf1
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 175373337
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b18d3b20ad94631a3c015a78d3b20ad900f1a3c00000000600ad40007a14015a03d3a80ad91e31a3c
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b500000a0405d1e34574017518d15d0002c68ace8002c7a2959000b468a564000a7a2b3a005d00f4574
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85241048) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a0a0000e080029e9dd35000b1a774d4ad91e347a90000a564a040005159b152b6403d1ea4ad946347a9
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b1a2a4ac0568000403015a7a2a4adb27c6318d26c9e001e349b2780f18d26c9e78c6348002d14a6e6
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d0f1a00f48c6278c4078c68a3d1545280038000), (unpackWindows 5 3 5 0x15b2015a56a00028000), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85241048) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 175381337
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00f30320c0fb0ccd30c340ccd0f33700f1f00c400f13033000300ccc0f330f0330030d
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 175413337
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab63b367448ad8ecd9d10055e6cecb064579b3b2c19158014cb08ae4001dc500003b367140000000060000066ce1802ad0001dc5005580eeca0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb6766cb62b60000a1d000a7766cb56c89dd9b2d8ae40000a0400000032818ad94cd9d1191580eecc82ad00000a0400059c3281
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736137275204) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000163a2b602998d95a0a0000e0972280003822ad967663662b659d98d95b220a66cb4ab61dd98d98ad87766364ab602998d9
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6456000254d915bb3663b01574cd98ed915d33663b0156000100d915800763b5b2203b97996c8e6ce5e65b220051798055bb3663b
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778888590) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1565744012077) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x14cd9d93bb34cd9d9b0014cd9c03b80038000), (unpackWindows 9 3 5 0x45725b2315b0ab6322b015655a00028000), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736137275204) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778888590) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1565744012077) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 175421337
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1f714140400005d20c50100001a483140452c8000005010052d73d27d00014b7dc5d2840000000031404000571749a2c00001749a4850014b00749f2014b200007485000000000030000001c5d20c00000049a4830000001f717485052d07173d234
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14b5d26904b0052c0000200c014b7dc5d04b0001527dc5d48000549a48b0e2d035f7173d2852e149f717620001400002c3852d071748d692c81400001c08014b7dc6214100014749f70b400053d27dc2d14b4127dc6174000571748b0e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1240929301) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x3d27c749f49f71749a7dc5d26927174973d200749c5cf0001c0000), (unpackWindows 5 3 6 0x52d00052c52c8000140000), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1240929301) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 175429337
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x14d49150a9e05c0000009e02a7817000053542a78254800000550a72780d0000016029c9e0340000001d42a78170014d2000001d41400000029c9e0505000000142a7803000000000000000c00000001c9e05030000000080a9e00c00000534000752520
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x3523df9d145495a0d48f7ca9d1525683523df00745495a0d48f7c7451525683523df45145495a123df68a9d14546448f7da50a9d1519123df6914514546448f7da007451519123df6874514546448f7da9d1451519123df6a02a745464
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1314477695885923428) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x48f7da80a9e064a400001401d49623548f7da9d145464a523df68a9d15192948f7da50a9e064a523df6801d15192948f7da1d145464a4000000a9e00c501000000000003140400000278140c50148f7da0001d464a523df69145151929
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x3525da2a74542a5400176942a780a953525da1d14542a54d49769145150a953525da9d14542a54014d4a029c9cf810005da0001d42a5453523e74549627d14d48f1d152589f453523d14549627d00535250a7273e04d4976801d150a95
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1419990622773) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5860396976047361) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1d49625c58000002782589716000005727814343800001542a780d0e00000580a9e03438014d48a9e029c9d14d2050000001c08014d49145429c9d00535200750a7274014d48745429c9d0053529d150a7274000014000000d0e
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x3df69950a9d14548f7da6602a7451523df6994514514548f7da667451451523df6992a74514548f7da640007451523df6990074514548000536780a7274a00014d1d429c9d28000535150a7274a3df6990000074548f7da64745145152
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5863220151097150) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x14d000000200c000534a7278125314d48f1d429c7e7853523d150a71f9e14d48f9e029c7e78f7da64750a9d1823df6994542a7460853525e74542a76a14d4971d150a9da853525d14542a76a0000172a780a9da8f7da66780a9d182
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x14d4979d15256a2c00005ca9e095a8b0000170075256a2c53525c745495a8b14d4974515256a2c000534750a9d28300014d4542a74a0cd48f7e745429a733523df1d150a69ccd48f7d145429a733523df2a780a69cc000536780a9d283
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 957287325312916083) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6322682767210) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 411905256065685) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 38 4 6 0x80a72750a7279e02a74542a71d42a72a78259d15254515251d152500752529c9e080a9e050a9e09e029c45429c1d429c7278142a74549d14544514541d14540074540001d480a9d150a9d12a74519d14514514511d14510074510001d12a780a9d150a45150a1d150a00750a000007000000), (unpackWindows 10 4 6 0x3523df48f7da14d49700001700535214d48f00014d005348000005000000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1314477695885923428) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1419990622773) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5860396976047361) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 3) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 3) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5863220151097150) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 3) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 957287325312916083) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 3) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6322682767210) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 3) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 411905256065685) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 175453337
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5cd23456c2b500000a04002c68ab64015b48d37200029e8ab64017203d15b005680f4da02b647a468f0ad40007a14000000006000002ad41800001455a850ad94691a3c
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a000100c056d156953000aab51a39b2780f48aa6c9f48d22a8ad9468a7d96a0a0000e08002c69bcb500016a0ca040029e9bcb52b647a29f64002800068e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x28ab2ad4a46803d23489e918d147a280038000), (unpackWindows 5 3 5 0x15b2015a56a00028000), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 175461337
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf400f1fc3c7c0cc000c0f330fccc3c031
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00ff03e3c00f30320f3f4fcfdff3f4303e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 175469337
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30ff33e3c00c303eff3f730323ccf83cfd003c7c03df033000303ccc3f330f00c4fcfd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 175493337
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cf7c03df0cf400f103f33c031033c7c0cc3cfc0fff03c3c000303ccc00f303f3c003cc
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc33f30cf3c33c00c333e0fcf8f0c3cc0cbcffd0fff7c3fdf33f43cfd0cff4303e
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 175413357
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35ae281000106b8a0405580ed74c2ad00000a040000003281000106b5c500003a0d71400000000600ab400077140000d6b5c5000035d0714
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156000100c002c1ad6ba000ae835ae8002b5d06ba000a0001638ab980076ba015603ba6840029dae82d5a0a0000e08002b5ad6ba
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60875393) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6ba076b9d06c1ad6b5a03b40038000), (unpackWindows 4 3 5 0x15655a00028000), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60875393) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 175493357
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc7c03100cc4f33100f30f3cc000c3c0cc033300fcc
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c33f20ffc8303efc3c83cf20fcf730320c3cbfcf2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3f00), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 175381377
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13700f0a6da4dc03c29b5b7400002810000000ca066ea00076c1000a786f0b1d469e1bc5c00000000600ab400078146dd0001e050ab40000281
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99e1b7637526786dd8e6ea43789b60156000100e8db8000403751a0002e7805580f0da2ba0a0000e08002800058e00010de265a8db80f0da2
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859316098) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3603c00038000), (unpackWindows 12 3 5 0xa36f3751d498013a4dc09b9d4680ab6dd055a00028000), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859316098) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 175421377
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d0c0c43c31003c43ccc000c3c0cc0c333c031
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30cf0030c30c303ecc0c8f0323ccc8033e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 175461377
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13700f0aedacdc03c2bb5b7400002810000000ca066ea80076c1000a786f0b1d569e1bc5c00000000600ab400078146dd0001e050ab40000281
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99e1b7637566786dd8e6eac3789b60156000100eadb8000403755a0002e7805580f0da2ba0a0000e08002800058e00010de265aadb80f0da2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859316098) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3603c00038000), (unpackWindows 12 3 5 0xab6f3755d598013acdc09b9d5680ab6dd055a00028000), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859316098) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
