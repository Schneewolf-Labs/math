import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def c0M : Machine 4 := unpackMachine4 1999649207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 3279649207
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4559649207
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 5839649207
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 8399649207
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 9679649207
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 10959649207
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 12239649207
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 14799649207
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 16079649207
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0040001c000700c000000300000300c0c0
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0430c100f0400c1c0c04c3010cc0700c1
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c9tll c9tlr
noncomputable def c9trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03c800320cf04003dc00f4c032
noncomputable def c9trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ff0033000fcc0ce3003800cec03380033
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trl.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trr.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 17359649207
noncomputable def c10tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ae6cd35838001554d60e00054d35838539a04d60e1ae68135838539b34d60e14e680538386b9a014e0e1ae38000100000000004014e380001000014014e0e00050135838
noncomputable def c10tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735c000a6740000a69529000000088040000009511029c000a6740055615838539b58560e14e6ce158386b9b54d60e00054e158386b9b38560e1ae6d615838
noncomputable def c10tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436353255480) c10tlll c10tllr
noncomputable def c10tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29d0aa6ad5cd742a9ab5735c29a6ad40a726a9ab5735c9aa6ad40a70009ab5735c0026ad400026b052900010aa54a40000a7052900010ac14a40a70a69ab5
noncomputable def c10tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9a0001c9800500537266b9a00012280050000726539a0001c99cd742b0ab500080001229cd726b0ab5735c29c2ad40a726b0ab5029d0ac2ad54e6800048a
noncomputable def c10tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44839668405) c10tlrl c10tlrr
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40539433) c10tll c10tlr
noncomputable def c10trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14e6ce157266b9b3855c99ae6d535726001554d5c994e6d53572600153855c980054d35726539b34d5c994e681357266b9a014dc9800501357266b9a04d5c99ae6cd35726
noncomputable def c10trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9b34d530800555354c26b9a04d53080054d354c2539b34d5309ae680534c2001404d530800500534c2539b5855c99ae6d615726539a014d3094e681354c2
noncomputable def c10trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432442662) c10trll c10trlr
noncomputable def c10trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735c0009b3c0a700096d7029c0000e0dcd70000383029c0009b3c00556154c2539b58553094e6ce154c26b9b54d53080054e154c26b9b3855309ae6d6154c2
noncomputable def c10trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29d0ac1b5dcd742b06d7735c29c1b5c0a726b06d7735c9ac1b5c0a742a96d7735d0aa5b5c0a726a96d7029c29a5b5dcd70a696d7735c9aa5b5c0a70a706d7
noncomputable def c10trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859010263) c10trrl c10trrr
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436353254594) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436264249126) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1585670ad5359a6a04d4029c2b04d6029c2154a6a914d200240010000), (unpackWindows 6 3 5 0x1cd7014e6b9aa7340050000), c10t⟩
theorem c10tlll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlll.values = true := by
  decide +kernel
theorem c10tllr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tllr.values = true := by
  decide +kernel
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436353255480) c10tlll c10tllr (by decide +kernel) c10tlll_closed c10tllr_closed
theorem c10tlrl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlrl.values = true := by
  decide +kernel
theorem c10tlrr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlrr.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44839668405) c10tlrl c10tlrr (by decide +kernel) c10tlrl_closed c10tlrr_closed
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40539433) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trll.values = true := by
  decide +kernel
theorem c10trlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trlr.values = true := by
  decide +kernel
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432442662) c10trll c10trlr (by decide +kernel) c10trll_closed c10trlr_closed
theorem c10trrl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trrl.values = true := by
  decide +kernel
theorem c10trrr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trrr.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859010263) c10trrl c10trrr (by decide +kernel) c10trrl_closed c10trrr_closed
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436353254594) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436264249126) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 21199649207
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 22479649207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 23759649207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1999665207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 3279665207
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 4559665207
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 5839665207
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 8399665207
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 9679665207
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 10959665207
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 12239665207
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03383c100f40010000c000304032
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 14799665207
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100f40010000c000304032
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 16079665207
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070010000c000004c01
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4c3d3f0403dc0f4cfd
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3f23fc8cf2c0c80f2c3c83f2
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff3ce033b0ce0f38033
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 17359665207
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070010000c0000040c1
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200c8c3203c83fdc0f40fdc3f73fd
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce033b0ce333800e0fcb3f23fc8c0e
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f38033c0cf03f
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 18639665207
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003803203c80ce00f40c10f07c000000c000004c3d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 21199665207
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 22479665207
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100f40010000c000304032
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 23759665207
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100f40010000c000304032
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 719673227
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13007c010307c0c0004c0000030003033001
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc03303cf0f3c0c800e00f703d00cb00e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 719673247
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307c0c0000c003030001
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cc033c0f403200380f3
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 719673267
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3003b00ec0f4032c0c8033
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 719673287
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c307c0c0000c003030001
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03300c800e00cc0f3
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 719673447
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1f0f00010000c0030f3001
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3003b00ec0f4032c0c8033
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 847569207
noncomputable def c34tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1907d254940641f45d2501f07d17494000194952501f0780f49400000000040000600f4940641e03d25000065174940
noncomputable def c34tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a498c40002e8b63100012a2d8c60f80007a2500000008804000000b6110320001e8940001e8b631
noncomputable def c34tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132403374400) c34tlll c34tllr
noncomputable def c34tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3207a4a8f40c84a8ba3d83e12a2e8f40c82e8ba3d00012a498c40c81e8ba3d83e07a2e8f60f82e8ba3d
noncomputable def c34tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x641e0002079f0480003820008000162a0f84a92a3d0320ba4a8f60f82e92a3d03212a4a8f59048000382
noncomputable def c34tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265627306557) c34tlrl c34tlrr
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48834097) c34tll c34tlr
noncomputable def c34trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1949520b9907d17482e7c1f45d20b9f0780f482e001800020b800600f482e641e03d20b8006517482e
noncomputable def c34trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194951729907d1745ca7c1f45d1729f0780f45ca7c1f49520b800600f45ca641e03d172800651745ca
noncomputable def c34trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720086513710) c34trll c34trlr
noncomputable def c34trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x320ba2df4c0c81e8b7d383e07a2df4c0c800077d37c1f49517280c8000048383e0000120e0f800077d3
noncomputable def c34trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83e12a49f4e0f82e927d303212a49f4e0f81e927d303212a2df4e0f84a8b7d303207a49f4c0c82e927d3
noncomputable def c34trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265644054483) c34trrl c34trrr
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720086513098) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132317046814) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x149528ba00f49524ba48f494a8b5d167a2c0038000), (unpackWindows 6 3 5 0x20f801907c1ec83c0060000), c34t⟩
theorem c34tlll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlll.values = true := by
  decide +kernel
theorem c34tllr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tllr.values = true := by
  decide +kernel
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132403374400) c34tlll c34tllr (by decide +kernel) c34tlll_closed c34tllr_closed
theorem c34tlrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrl.values = true := by
  decide +kernel
theorem c34tlrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrr.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265627306557) c34tlrl c34tlrr (by decide +kernel) c34tlrl_closed c34tlrr_closed
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48834097) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trll.values = true := by
  decide +kernel
theorem c34trlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trlr.values = true := by
  decide +kernel
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720086513710) c34trll c34trlr (by decide +kernel) c34trll_closed c34trlr_closed
theorem c34trrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrl.values = true := by
  decide +kernel
theorem c34trrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrr.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265644054483) c34trrl c34trrr (by decide +kernel) c34trrl_closed c34trrr_closed
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720086513098) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132317046814) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2127577207
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e30c80f203383c1033430100000010304032
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 14927577207
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803303c803230c800e00340c10f040010000c000c040cd
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 847585207
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320ccc83032333340032cc0c800cd3033400c1000000001033040ccd
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3300cc00f3303cc330eccc3b300e00038300e00c380033
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 3407649207
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd000430100000c00f000c1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380ce30c80f20fc83ce
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 4687649207
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f040fd00c830100003c000040c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 5967649207
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f040fd00c830100003c000040c1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 8527649207
noncomputable def c41tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c000c0c30030000030003003300
noncomputable def c41tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc07001cf00fc00004c01
noncomputable def c41tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c41tlll c41tllr
noncomputable def c41tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f73c1c304cc10f04fc1
noncomputable def c41tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb03230cb3fd03f70fd0ff4032
noncomputable def c41tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c41tlrl c41tlrr
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c41tll c41tlr
noncomputable def c41trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3f23fc8cf23cc80f2c3c83f2
noncomputable def c41trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b0ce3338f0e303830ecc380ce
noncomputable def c41trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c41trll c41trlr
noncomputable def c41trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f3c3cc3333f38033c0cf333
noncomputable def c41trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c41trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c41trrl c41trrr
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tlll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlll.values = true := by
  decide +kernel
theorem c41tllr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tllr.values = true := by
  decide +kernel
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c41tlll c41tllr (by decide +kernel) c41tlll_closed c41tllr_closed
theorem c41tlrl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlrl.values = true := by
  decide +kernel
theorem c41tlrr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlrr.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c41tlrl c41tlrr (by decide +kernel) c41tlrl_closed c41tlrr_closed
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trll.values = true := by
  decide +kernel
theorem c41trlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trlr.values = true := by
  decide +kernel
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c41trll c41trlr (by decide +kernel) c41trll_closed c41trlr_closed
theorem c41trrl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trrl.values = true := by
  decide +kernel
theorem c41trrr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trrr.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c41trrl c41trrr (by decide +kernel) c41trrl_closed c41trrr_closed
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 9807649207
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f040fd00c830100003c000040c1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 11087649207
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf070c13304f010c073010304001cf00fc0330000003030c00f03001
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f23cc80f20ccb03230cb332cff70fd0ff733d3f0433d03f4032
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfce0f3b3cec338f0e0338cce0c3b00e3038ff20fcb3f2003b30e
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cfcfcf0f30fcf333c0cc33303cc00f
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 12367649207
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3203c80fd0ff40320c040c100003c000043c1
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c333003c0cf03383ce0fc8ff20038033
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 17487649207
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f20cc803230c8f320ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330f3b0ce333b3ce3c38c0e0c38ff20fcb3f200380ce
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 21327649207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203043c103f400100000c00f00301
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03c83f200383ce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 22607649207
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f040fd00c830100003c000040c1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 23887649207
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f040fd00c830100003c000040c1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 2127657207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc3200380ce0f040fd00000010304032
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14927657207
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00c8c3203383c100f40010000c0003040fd
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 2127673207
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fd00c80c10000001c0070c1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f3333bcce00cf3f3
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 8527673207
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc83032003f4003d0c0f4c0fd00304000103004f00000000300000c000cc1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003c00cf0cfcc00f300fccc00f000cc30ce3c338300e00cc8000e00c38c033
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3300), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 14927673207
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38c0e00c80fdc3f4c3200f40c1c3040010000c00c00703d
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c0ff3f3f3cc3f33fcc0f3c3cc033333bccec0cccf3
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21327673207
noncomputable def c54tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x38fe0b14ce80000002080100260b16c887495b35787838fdb35787800560b16cc83095b3578784495b3578784ab400f6c6000000000400186c00f6c6000260b16c606495b357878
noncomputable def c54tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x44947b682b564947b682b52ac9abc5e957ee9abc5e9530947b682b500307b6566d1261abc5e9500018b62225184800722254a58007222500018b642551289abc5e95
noncomputable def c54tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 727057) c54tlll c54tllr
noncomputable def c54tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x74940002c3e186c007304644940002c3e0030000242e30940002c3e64940002c3e24240000e022c240000e025271abc5efd52718a65efd72718a65efd7271abc5efd0010000160a
noncomputable def c54tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x2ae5abc38be52e5abc38be72e58a638be7ea5abc38be12e5abc38be00547b664ae00558b664ae00247b6448600247b6304600258b6304600258b6448652e58a638be
noncomputable def c54tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5133560131654) c54tlrl c54tlrr
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8011317150389) c54tll c54tlr
noncomputable def c54trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x36600001e1f5a600001e1f0001b111203184800012034a5800012030001b21120338fdb413cc638fc7b674d66495b413cc63095b413cc64495b413cc67495b413cc638fd8b674d6
noncomputable def c54trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x72e532f72737ea5e2f727312e532f72732ae532f727352e532f727374943915a5b0025e2f726344943915a5b0030391364b30943915a5b64943915a5b7ea532f7273
noncomputable def c54trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 455813683) c54trll c54trlr
noncomputable def c54trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x126000f4adb128800f4adb7ee9b41629772720b17e9b0055e2f72cb1261b4162971289b41629772e5e2f72732ae5e2f727352e5e2f72730025e2f728b2ac9b416297
noncomputable def c54trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x4a798b66b077e798b66b077271b357ef34a787b66b077e787b66b077eea0b14adb38fde2f52eb128a0b14adb7ee800f4adb12620b14adb2aca0b14adb5271b357ef3
noncomputable def c54trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2939906116315) c54trrl c54trrr
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1298660291187) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7895672174782) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 7 0x6d05abc62d87b66cd60b1629800f001c000), (unpackWindows 24 2 7 0x38fdfba72e54b92ae44b92ac92ad7ea5d25649512530944a2727149c186c4984a58015184800c0024000), c54t⟩
theorem c54tlll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlll.values = true := by
  decide +kernel
theorem c54tllr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tllr.values = true := by
  decide +kernel
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 727057) c54tlll c54tllr (by decide +kernel) c54tlll_closed c54tllr_closed
theorem c54tlrl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlrl.values = true := by
  decide +kernel
theorem c54tlrr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlrr.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5133560131654) c54tlrl c54tlrr (by decide +kernel) c54tlrl_closed c54tlrr_closed
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8011317150389) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trll.values = true := by
  decide +kernel
theorem c54trlr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trlr.values = true := by
  decide +kernel
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 455813683) c54trll c54trlr (by decide +kernel) c54trll_closed c54trlr_closed
theorem c54trrl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trrl.values = true := by
  decide +kernel
theorem c54trrr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trrr.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2939906116315) c54trrl c54trrr (by decide +kernel) c54trrl_closed c54trrr_closed
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1298660291187) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7895672174782) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 2319521207
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03380c10f0400100000c00c04032
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 3599521207
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03c800e03380c10f0400100000c00c04032
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 15119529207
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 15119537207
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 15119545207
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 15119553207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 15119569207
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 15119577207
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 15119585207
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 15119593207
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000400d
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15119609207
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 15119617207
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33043c103073013c070c13004001c0040c00000c00c300301
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ce003b00ec33b03203cb03d3f0403d00cb0f2
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 15119625207
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c070c00000c000300cc0
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f73c103070c10f04fc1
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230c80f2c3cb3fd03f70fd0ff4032
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fccce30380cec338033
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15119649207
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 15119657207
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 15119665207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 16399521207
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cc04f01030700130070c000000c00004301
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03fc0380cec3380f2c3c8032cf04fc1c0c800e
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 17679569207
noncomputable def c72tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c000c0c30030000030003003300
noncomputable def c72tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc07001cf00fc00004c01
noncomputable def c72tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c72tlll c72tllr
noncomputable def c72tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc0373c1c304cc10f04fc1
noncomputable def c72tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb03230cb3cd03370cd0f34032
noncomputable def c72tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c72tlrl c72tlrr
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c72tll c72tlr
noncomputable def c72trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3f23fc8cf23cc80f2c3c83f2
noncomputable def c72trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b0ce3338f0e303830ecc380ce
noncomputable def c72trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c72trll c72trlr
noncomputable def c72trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f3c3cc3333f38033c0cf333
noncomputable def c72trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c72trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c72trrl c72trrr
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tlll_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlll.values = true := by
  decide +kernel
theorem c72tllr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tllr.values = true := by
  decide +kernel
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c72tlll c72tllr (by decide +kernel) c72tlll_closed c72tllr_closed
theorem c72tlrl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlrl.values = true := by
  decide +kernel
theorem c72tlrr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlrr.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c72tlrl c72tlrr (by decide +kernel) c72tlrl_closed c72tlrr_closed
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trll_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trll.values = true := by
  decide +kernel
theorem c72trlr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trlr.values = true := by
  decide +kernel
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c72trll c72trlr (by decide +kernel) c72trll_closed c72trlr_closed
theorem c72trrl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trrl.values = true := by
  decide +kernel
theorem c72trrr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trrr.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c72trrl c72trrr (by decide +kernel) c72trrl_closed c72trrr_closed
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 17679593207
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032003c80fcd0033403cd000c80301003040cc00000000c00000403c1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0f33000cc0333000fc000e0033833f2033c83cf20ffc80cce
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 17679633207
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0f040fd33f430100000c000040c1
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00cc03f30fc00e30cbc3203c80ce
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 17679649207
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f20cc803230c8f320ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c75tll c75tlr
noncomputable def c75trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330f3b0ce333b3ce3c38c0e0c38ff20fcb3f200380ce
noncomputable def c75trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c75tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c75trl c75trr
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75trl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75trl.values = true := by
  decide +kernel
theorem c75trr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75trr.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c75trl c75trr (by decide +kernel) c75trl_closed c75trr_closed
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 18959521227
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003803203c80ce03040010c0400c00000c003303c1
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 18959521267
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f03380f200380330f0430103040cc00000c00004032
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 18959521327
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf333f0c0c30f0c033000c30300c000003000f03c0c
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3830e0cc80f20fc80c10f040013f33fcc0c04032
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff303cccf3f3cc3333cccc330f38033f0cff33
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 18959521347
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f03380f200380330f0430103040cc00000c00004032
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 18959521367
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1000c80cc103c0400c100f0430cc0000403c00000000c0003300301
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fc00f30c0ccf033000fc00ce00f38000e003c803f200c380033
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 18959521387
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e03383ce03c83f20f040320cc800e
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 18959521527
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf20f040320c07ffc00040c10ff0cfcf3f03c000000c003f0ffc
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc33f0cc3ce00380ce00ccc3f
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 18959521547
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f03380f200380330f0430103040fc00000c00004032
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 18959521567
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800c100f040fc10c3f000010000000c0003f00301
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf033000fc303f00f38003300fc8000e003383033
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 18959521587
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800e00c80c10f040f20004cfcf3f03c000000c003f0301
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3f300fcc330f38033f0cfc3f
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 2447521207
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f04032000000103040f2
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 3727521207
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f04032000000103040f2
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 15247529207
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15247537207
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 15247545207
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 15247553207
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 15247569207
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 15247577207
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 15247585207
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 15247593207
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100340010000c000304032
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15247609207
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100f40010000c000304032
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 15247617207
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c1c004c010000c0000040c1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00e033b0ce03cb0f2c0f4032c0c800e
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 15247625207
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fdc0f4fc100f40fd0f040c1c3040010000c00c0073c1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00cf0ce333b0333038cf200380f200c8c32c3c80ce
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 15247633207
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0ce03c800e00cc3c100f40010000c000304032
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15247649207
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003803203c80ce0f0430103040c00000c00000403d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15247657207
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100f40010000c000304032
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 15247665207
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c100f40010000c000304032
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 16527521207
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c10000001c0070c1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00ec0c80f2c3cb00e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 17807569207
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c304c010304cc100073003c00c0000030000c03001
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf23cc8332ccc80f2c0cb3cd00cb0cdc0340cd0f34c32
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf38fce33380cec3383cecc38c0e0c3800ecfc8ff2c038f0e
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 17807649207
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f20cc803230c8f320ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330f3b0ce333b3ce3c38c0e0c38ff20fcb3f200380ce
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 735673247
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c307c0c0000c003030001
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03300c800e00cc0f3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 735673287
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c307c0c0000c003030001
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03300c800e00cc0f3
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1061953247
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04c0c00040c00000c00c303001
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00cf0f200f80fec034032cf04fc100340f2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1061953447
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c13c04301cc07f01c004c3c00040c00000c00c303c01
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303fb0fe00f80f2c3cb03e00c800dc034fc10f073c1ff07032
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1189953227
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c13304001c004c0000030003030c01
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00cc03ec0f80fec0c80f2003700d00cb0f2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1189953247
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040010000c003033001
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3f80f2003700d00cb0f2
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1189953267
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c100070010000c0030300c1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03e03fb0fe03cb0f2c034032c0c803e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1189953447
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f307001f004c3c0000c0000040c1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f803300fb03e03fb03203cb00dff0400d00cb0f2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1189953487
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe00cc0fe03c803e33f800d03043c1f0f00003000c3c0004032
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 805993207
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c004c010000c000007c01
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc03ec034032c0cb03e
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1061993227
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30300c0c300cc00c0330000030003000f00
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f0100070013c300ccc330c01
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb30d00cb032003700d0f073c13f0430d
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0fe00cf0330cfb33ec3c803ec0f80fe
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1061993247
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00000c003c030c0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f010304301c330001c007301
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb30d00cb00dcf04fc1003430d
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc0fec3c803e0cfb0fe
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1061993267
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc330c0c3c300cc03030c00000c003c00cc0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f01c004301cc040c1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb30d003700d0c34032
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3f8033c0cf33e00fb03e0cf80fe
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1061993287
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0030c00f30033c00cc003f000000030000f00000c0
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d0030403c10003400010f030330c0fc300301
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe000f80c3e003f800f203c340032030c80cf2
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303ccccf330fccc333300cc0c33330cccf33
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1189993227
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300c3030fc00f033c000330c03c000c00c00000c000c00cc00cc0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c0700130073013f303cccf330cc3c300cc3330001
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3c833200cb032ccc83cd0c3730d00343c1cf04fc1c0373cd
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330ccf333c0cf3fe00ccc33c3fb33e03fb03ecfc803e0cf83fe
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1189993247
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4f0c3330fcc3300fc00000c003c00c0c
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400dc03430d0f073c1cc040c1c304fc1
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8cf20fc803e0cc80f20f373cd00cb0f2
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033c3f83fecffb033
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1189993267
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c004f0c3330fcc3300fc00000c003c00c0c
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3700d0c3730dcf04fc1c304cc10f0400d
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf8cf2cfc803eccc80f200cb0320ccb0f2
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cff803303fb0fe0ffb033
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1189993287
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd000c803c10003403cd0fc3000010000030000c03000c1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcc0033300cc0f33000f800fe0c3c80cf20ffc80cfe
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part016
