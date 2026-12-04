import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def c124M : Machine 4 := unpackMachine4 1189993447
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c100f0400c13c007f0013c304f03cfc0f330000000030000c0f00001
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cff0fe0c3f8f0fe000cc003ef00fbc032f00340032003c800fe
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1189993487
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe00cc0fe03c803e33f800d03043c1f0f00003000c3c0004032
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 422033587
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8934033207
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4001030403d3c00cc00000c000c00fc0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3033cc330cc803e0cf8f33
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 11494033207
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00040c100f4cc00000c003c00fc0
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3033cc330cc803e0cf8f33
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 102049287
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc300cc00030f000000c000c000c0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1c3043013c30001c007301
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200c833203c833d3f0403dc0f733d
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c30c0f303030c0030cf80fec3fb003
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 166049287
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c0fe00f833ec3f80f200c83320cf4fc100f703dccf70f2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 230049287
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c0fe00f833ec3f80f200c83320cf4fc100f703dccf70f2
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 294049287
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4300ccc03300c000000300000300c0c0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c1c0304330100c07030130c073301
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c132tll c132tlr
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000c0003c000f00fe000f800fe303fb00f2000c800f2000f4c3c10cf0733c1c00f4c0f2
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 422049287
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb00303c803d00c803e03040010c040c00000c0030303c1
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 486049287
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f013004301cc040c1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb33d00f703d0cf4032
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c3fb003cc0f33e00fb03e0cf80fe
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 742049287
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033cccc0fe00f833ec3f80f200c83320cf4fc100f703dccf70f2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 934049287
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf04030100304300c000003000003000001
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cf30333c0cc00fe000c800f2000f8c033
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1062049287
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c100004330c0fc3003010ff000cc00cf0000c00000030000c300300c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f333fccc0f3033f8c033333cc0cf2000f8003200cf40f3d003c800fe
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1126049287
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10c073013c070c1
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c833203cb33d00f703d0cf4032
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccc0fec0f833eccfb0fe
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 15398049387
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f013004301cc040c1
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb33d00f703d0cf4032
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00ff33e00fb03e0cf80fe
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 166049487
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4303ccc0f300c000000300000303c0c0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030400c1c0307c301f00040301c0c04f301
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c140tll c140tlr
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00f00fef03fb003ef03c8003e003f800f2000cb0032000f703c1f0f04f3c1c00f700f2
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 294049487
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0400c1c0307c30100c0703013cc0400010c0f3303cc030000000c00000c0f03030001
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00f0003f000fc0fe003fb00fe0000fc0f2003cb00f2c00f7c3c13cf04003d000c8003e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 422049487
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fbc0303c803d00c803e03040010c040c00000c0030f03c1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 934049487
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fbc3303c803d00c803e03040010c040c00000c0030f03c1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1190049487
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c04c3c0000c000303c3c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f803e00f403203c80fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 102065287
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f04c3c13030400c1c030403c1c0007300c0000430000000300000c030c001
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f8c003003f8003ec00fb00fec03cb0032003cb003dccf04003d000c8c0f2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 166065287
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0433c1c030403c1c0f040001c0004300c000003000cc03000c1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe3000c003e003fb00fe003cb00f2000f7003d000c8c0f2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 230065287
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c10cf0403c1c0304c0c1c0f040001c0004300c000003000cc03000c1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe3000c00fe000fb003ec03f800f2c03c80032000f7003dc00c8c0f2
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 294065287
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c1ccf0703c1c030403c130f040001c0004300c000003000cc03000c1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc000cc003c03f8c0fe0000cc0f2000f800f2c00f40032c03c800fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 422065287
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00300c80f200f80c10f04c0c0000c00000403d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 934065287
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033cc0ccf033003f800f2000f8c033000f400c100f04300c000003000000040032
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1062065287
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf04003d0fc300001003043fc00c03030c00000030000cf00330c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff3300ccc0f3333cc003e003f800f203cf40032033c80cfe
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 166065487
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c1f0f07c0c10030700c100f040001c0004303c000003000cc0f3c001
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fe3c00c00fe000fb003ec03f800f2c03c80032000f7003dc00cbc0f2
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 294065487
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c1000f703c1c030403c1f0f040001c0004303c000003000cc0f000c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000cf003f03f80003c000c003e003fb00f2000c800f2f03cb00fe
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 422065487
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc0300c80f200f80c10f04c3c0000c00000403d
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 486065487
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef00c0f230f403200f80c10f04c3c0000c00000403d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 550065487
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330f80fe03c8c3d00c803e0f040010307c000000c0030f003d
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 742065487
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00040c10f04c3c0000c00f003c3c
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f803ef0f403203c80fe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 934065487
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc3300c80f200f80c10f04c3c0000c00000403d
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1190065487
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfe00f803203c80fe0f040010304c3c0000c00f0f003d
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 102073447
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c01030703c0000c0000f0001
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f80c3c30f03200f703d00c803e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 102073487
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c100f303c00030003000001
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc03030f0c3c0c803e00f703d00cb03e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 16934073207
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c300fcc3e30c803e030c0fd00f4c3d00040003003c000304032
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 422073207
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc833d00c803e0304cc000043000000c003c0003d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 486073227
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc03030f0ccc00f00000300030030c0
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f013004301cc040c1
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb33d00f703d0cf4032
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c3f80c3c30f33e00fb03e0cf80fe
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 486073247
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13c04301cc040c10004c0c3c30f000000c003303001
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c303f803e0cfb0fe03c80320cc833d00f703dccf70f2
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 486073267
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013c30001c004cc00000c003c00c0c
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f04cc13c040c1c3043c1
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb33203cb0320cf733d00c8332
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c0fec0f833eccfb0fe
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 486073287
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013c30001c004cc00000c003c00c0c
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f070c1cc04f010304cc1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3eccc80f2c3cb0320cf733d00c8332
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cc0c0c3c30f0fe0cfb33e03fb003
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 550073207
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030c3320cf403200f80010304f000000c00330003d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 742073227
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013033c0c00030003000001
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03e03cf0f300cb032f30403dc0f403e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 742073247
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cc03ec0f403203cf0c1c0040c1f0300003000c0c000403d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 742073267
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc03ec0f4032c0cb03e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 742073287
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307c0c0000c003030001
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c0f403200f80f3
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 742073447
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1f0f00010000c0030f3001
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0c803e00f703d00cb03e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 8486073207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010304f000000c000c00cc0
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03cc3320cf4f3d00c803e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 11046073207
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e03cc3323cf403200f8c3d030403d33000003000f00000433d
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8550073207
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc100f4cc0f3000010c00f000000c00f003f00
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e3cf80f30cc803e0cf4f3d00c8c3e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 11110073207
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc000040c13c03f000000c00f000cc0
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e3cf80f30cc803e0cf4f3d00c8c3e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 18790073207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32f0f4cfdf3f40c100f7c000000c000004c3d
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30fbc3303cc0ff
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 2214073207
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1000700100030003000c01
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f0f333cfcf300fb03ec0f4032c0c80f3
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1062073227
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccf00cc00f00fc003033003c00c0000030000c030c0
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c833dccf703200f73c13f04cc103070c10f0703d
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf3cffb0fe0ff80f3ccfb03e0cfb3f2c3c83f200f80fe
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1062073247
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333cc3030f0c33303c0cf00f000000c003300fc0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f70c10f073c1cc04f0100070010c040c1
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f20cc80f2c3c83fdcff40fd0cf733dc3f4032
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3fe0cf80fec3f80f3
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1062073267
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f30fc03030f0c33003c00000c003c033c0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10c073013f30001c004f01
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2ccf403200f703d0cf7032
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc3fecff80f3ccf80fe00fb03e0cfb0fe
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1126073227
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c0003000300300c
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c13307001cf30fcc0004c01
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e00cb03200f83fd3f0403dc0f73fd
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1126073247
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703dcf070c10f04fc1c004fcc0004c0c0000c0033300c1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f30ff80fec3f80320ff73fd00fb3fe
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1126073267
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d0f070c133073c1c004fcc0004c0c0000c0033300c1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cf3fe03cccf3c3fb03e03fb032cff403200f83fe
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1190073227
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc003300c00030003000c0c
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c13f30001c0070c1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3f23fc803e00cb032c0f43fdcff43f2
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1190073247
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff703dc3f4fc10f073c100f40c1000700133300003000c0c3f330c1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cf3fe03cccf3c3f803e03fb3f200c83f23fc83fe
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1190073267
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304001c004ccc0000c003030fcc
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff703d0ff4fc133043c1cf0403d
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c188tll c188tlr
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3cff80f333cf0fec0f80fe3fcb0320fcb3f200f83fe
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1068329287
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073013c070c1c00700c00070c000000c00030301
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe00ccc3ec3c803e03f8c32f0c8ccd03370cd00c80f2
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1196329287
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc103370c10f073c10007001000000cc0300c1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00cc03e30f80fef0c80f2333403230cb0f2
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1068329387
noncomputable def c191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33330c033300c00000c0003030c
noncomputable def c191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cd3f340cd0c040c10f04ccd
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c191tll c191tlr
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330ccc0fe0cf8f3e00cc03e33cbcf2fccbc320cc8f3203c8c3e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tll.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tlr.values = true := by
  decide +kernel
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 428329587
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400103040cd0cf00fc000030000f03fc
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f833e030ccf230c83323cc8ff2
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15148353207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xdcf04fc1c304f0103043c10c04001c0040c00000c00c303301
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f00cc03f03f803e30fb0fe03c8c32f0c8ccd03370cd00cb0f2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 15276353207
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400dcf04fc1c0340c1c3040010000c00c0043c1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f03fb0fe00cf0f200fbc3200c8c3203c8c3e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 21100353207
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd03c3400cd00f04030100304030d0ff003cc00cf0030c00000000c0033000001
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f23fcc800f23ccc8fc320ccc83f32030c830323c0c83fcd0f33433cd000c83c32
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf030300c0303033f83f3e003f800030f0f8303e030f8fff23f3c8f3f2000f8333e
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33cfcc33f03cfcc0ff330fcc03f030fc0fc30330c03c3000fc033f
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21740353207
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd000c803c100c3400cd0000403010000000c00c30000c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc03f303fcc003f0c0f800fe3c0c800f2000f800f3
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 24748353207
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230c833203040cd000030000043cd
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c33fc803e0cf83c3
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 44369207
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf833e33c83323cc8ff200c80cd0f3400100003000304c32
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 7788393207
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400c100f0400cd033000001000000c00003000301
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc323c0c80c320f0c800320f33433cd0ff343032
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf8fcf23cfc8fff2003c8f0f23ccc83f323fcc80cf2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f033f8030300c3c3f3e030f83c3e0ccf800fe
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 20588393207
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8f0320ff3430cd0cf34003200f040301003040cc00000000c00000400cd
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f033f83f3e003f803030c0f8fff2000f8fcf23c3c80cf23cfc8333e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 172393207
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3200f80cd00000010304032
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 7916393207
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c1000000c000000403c1
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3320f0c8fc320ccc8f0320ff3400320c0c80c32
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cfc8fff2000f80cf23fcc800f23c3c8fcf2
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c00fe0f0f8333e0fcf80cfe
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 20716393207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c800f2000c833cd0ff3430320033400c100f040001000000cc000c0430cd
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cfe0fcf800fe00c0c003e0c0f8f3f2033c8fcf23ffc8333e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1580393207
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033403200000010304c32
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 7980393207
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033403200000010304c32
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14380393207
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc00330c803e0c0c00d03340010000c000304032
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 20780393207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c8f032003c800320cf343fcd0c0c800cd0030403c1000040000003000cc000c0430cd
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f000fc033f0030c0cfe00c0c0cc30fcf8303e0ccf8fff23f3c8f3f2000f800fe
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 428393207
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 492393207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 556393207
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 812393207
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cc1f3040c10000001c0070c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf03e00c8c3200f8333
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 2220393207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc304cc1f304c01f0040010003000c0040c1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cf33fccccf3c0f8333c0c8c3200fb333
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 15020393207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0df0340cd00040c10000c00f00000d
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cc03f30ffc3300f803330cc333
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 2348393207
noncomputable def c214tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2201000146888040ab00f175052ac03c5d426ab00f175052ac001dd426ab0007750000000004000001e8d10002ac001dd4153b0007750
noncomputable def c214tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a9403bb56400500eed59029403bb5654a500eed5952a6001e9366a98007a4d000146a54440050007a4d02a6001e9355398007a4d
noncomputable def c214tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38161) c214tlll c214tllr
noncomputable def c214tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x52a603c69966a51e2ed5954d478bb5640a980f1a65001478bb5640a51e2ed5902a603bb5654a980eed599aa603bb5654a51e2ed59
noncomputable def c214tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29478a55a54a980e95699aa603a55a40051e295699a9403a55a553500e9569001403a55a40a500e9569529403a55a40a980e9569
noncomputable def c214tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840915557) c214tlrl c214tlrr
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457337068889) c214tll c214tlr
noncomputable def c214trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54e600026780021e8d48a52a6000267a6a9800099e54e60000e0a73980003829a9478a55a55351e2956902a60000e08002000048a
noncomputable def c214trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b4001d2e94a500f19a69a9403c66980a980f4cb654d4001e6980051e8d9a60294001e6994a500079a69a94001e6980a500f19a6
noncomputable def c214trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342179750) c214trll c214trlr
noncomputable def c214trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29403d2d3d53c80078d2000003d1aac00500f4b4f52b403c52ea6ad00f14ba9ab4001d2e953d00074ba02b403c52e94a980079c6
noncomputable def c214trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d478d2d3c0a51e34b4f529478d2d3e6a51e34b4f52a603d2d3e6a980f4b4f9a9403d2d3d53500f4b4f02a603d2d3c0051e34b4f
noncomputable def c214trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418682387279) c214trrl c214trrr
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1420828898490) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418713011561) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf401e27a340038000), (unpackWindows 10 3 5 0x1539cd5352a6054d5354d4a529405280050000), c214t⟩
theorem c214tlll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlll.values = true := by
  decide +kernel
theorem c214tllr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tllr.values = true := by
  decide +kernel
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38161) c214tlll c214tllr (by decide +kernel) c214tlll_closed c214tllr_closed
theorem c214tlrl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlrl.values = true := by
  decide +kernel
theorem c214tlrr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlrr.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840915557) c214tlrl c214tlrr (by decide +kernel) c214tlrl_closed c214tlrr_closed
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457337068889) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trll.values = true := by
  decide +kernel
theorem c214trlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trlr.values = true := by
  decide +kernel
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342179750) c214trll c214trlr (by decide +kernel) c214trll_closed c214trlr_closed
theorem c214trrl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trrl.values = true := by
  decide +kernel
theorem c214trrr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trrr.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418682387279) c214trrl c214trrr (by decide +kernel) c214trrl_closed c214trrr_closed
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1420828898490) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418713011561) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 3628393207
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ad46a54a6cab51a9529000146a544400051a22010000002544400051a9529759c7a37561d651e8dd58559c7a375600051e8dd58000000004000001e8d10055947a375600000002201
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ac03c5d46cab00f1751b3a6001e9355670007a4d759c001e936ceb0007751b3ad46e94e40ab51ba539b2ad46e94e6cab51ba529000146e94a40ab51ba529b3ad46e94a40050007a4d
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086824936745) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a603d32daca980f4cb655947a3669800500009a600147a36699d651e8d9a6759c0002678002000048a00087a3522ace98000382b2a603c69940a9800038274e60000e0ace9800099e
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15651e34b4f759478d2d3dd6700f4b4fb3ac03d1aed56700f4b4f001478d2d3c00000f46ab02ac03d1aed5651e8d4ea54f2001e3480051e8d4ea75947a353aacab00f46bb
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470757894598) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45500799589) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf401e27a340038000), (unpackWindows 12 3 5 0xb3ad65580ab59d3b2a6054dd672ace7594ab280050000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086824936745) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470757894598) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45500799589) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 4908393207
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158880efc518e2203bf1463888007945c462001e5155888007945c622001e5140000009511000126a54440000002201000000004000001e4d100000126888040050007945
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21e4d48ac462000227b118800038202a20000e0a31880003820008000122b18c00efc51001477bf14558c00efc5102b003bf14711c00efc518e3003bf1440a880ef95d
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3403896781905) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158a00077ca8e28001df280ac00ef8be8e30001e2fb18c00078bec468001df2958880078bec470001e2f80051e4d8a6c622000227800500008a602a203caed958c00078be
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc63003ca91c0051df2a47c47003ca91d58c00f2a478e3003ca91e38880f2a47c62203ca91c00000f26ab546e001df280aa00ef7ca562203ca91c0ac00f2a47
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404298483658) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441823127710) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf201de79340038000), (unpackWindows 12 3 5 0xc6311c6158c623802b18c46388ab11c46205440050000), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3403896781905) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404298483658) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441823127710) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 6188393207
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0f04301030430dff003c03f00cc000000c0f300001
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2fcc83323cc80f230cbfcd00c83cd3337ccd3f37c32
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f80fe33f83fe3cfbc3e0cf803e3fcbff230fbf3e
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3f0f30fcf333c0cc33303cf3f3
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 8748393207
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333403c10033430cd000040301000000c000330000c1
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332030c83c323f0c830320cf343fcd000c8f032
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e3f3c8f3f23ffc8f0f20fcc8ff32003c80cf2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f033f8033300c3c3f3e030f83c3e0ccf800fe
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 10028393207
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333400d3037c0d0c040c100000c000043c1
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83323ccbf3200c8c320f34fcdff37c32
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f833e3cfbf3e00f8c3e0fc8ff2ffcbc3e
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f00cc3330ff8ffefff800f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 11308393207
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0c040c100000c000043c1
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc32ff3403230c8332
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0ccc30f3c3cffe33fbcfe0ffbffe
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 12588393207
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f340cd3337ccd0c040c100000c000043c1
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0ccc00f3ffbffe00ccc0f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part016

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def c222M : Machine 4 := unpackMachine4 15148393207
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c10004fc0ff003013303f000303c000000c003c03cc0
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32ff343cd3f340323337f0d033430d3037c0d3c37ccd
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e3fcbcf20fc80f23ccbf3233cbff2
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffffe00cc3fe33fbcfe3ff8333
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 17708393207
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0c040c100000c000043c1
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc32ff3403230c8332
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0ccc33f3cfcffe33fbcfe0ffbffe
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 21548393207
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c800f2000c833cd0ff3430320033400c100f040001000000cc000c0430cd
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cfe0fcf800fe00ccc003e0c0f8f3f2033c8fcf23ffc8333e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 22828393207
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0c040c100000c000043c1
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc32ff3403230c8332
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0ccc33f3cfcffe33fbcfe0ffbffe
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 24108393207
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0c040c100000c000043c1
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc32ff3403230c8332
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0ccc33f3cfcffe33fbcfe0ffbffe
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 25388393207
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd0334ccdf33430103043c000000c000043c1
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f03cc3f30cfc0ff
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1132393207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83333fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 8876393207
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c1000000c000000403c1
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc83c323f0c8f0320ff3400320c0c80c32
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cfc8fff2000f80cf20fcc8ff323c3c8fcf2
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c033300c3c00fe0f0f8333e0fcf80cfe
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 21676393207
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c800f2000c833cd0ff3430320033400c100f040001000000cc000c0430cd
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cfe0fcf800fe00ccc003e0c0f8f3f2033c8fcf23ffc8333e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1068409287
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0cc0fd00c8c3200040c10000cc0303033d
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 7724409587
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff400103040fd3cf0cfc000030030f0ffc
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00f833e033ccf230c83323cc8ff2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 20524409587
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bd5eefbbf403ab1beefd17d5eefbbf45f571beefd2bd58271bf403aa09c6fd2bd5c6fbbf40001bbed8e0000027163800011bed8e17dc800099c000000004000ec800099caf7200026717d58271bf4
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x70271aa6000800012280070000aa6af560000e080070007cd55f560000e080ea8000382eafa001f2b40004e2971100017da5c440005f6c201000000088040004e2c20100000025c45d5e8007cad
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63064488948) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d5eeefb5de757b1bed77babeeefb5de757a09c5779d5e80005ceeafa09c577babec6fb5de03aa004fb197d58013ec6af56004fb1800246fb4b2001dbbeea9800202714b20009bbed2cbabe80005ce
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeafa004e39dd5e80138e7001d7ddf75dd5edf77daf001d38df75c00700138e7757b38df6bc0eadf77eeeeafb38df6bd7d5df77eeeaf5738dfbb80eace37eeeaf577ddfbbbabedf77daf
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637940952814) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953479334) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbee37ddf779c6e004c1388000), (unpackWindows 7 3 5 0xeaf7abe81d5001d5ead7d58000), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63064488948) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637940952814) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953479334) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 7724433527
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3c03f003c00000c00f00c3c
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040010ff0ffcfff0301
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f200fbc32f3f403230c80f2
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffe303c3fe03f8cfef3f8ffe
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 12588433207
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f040fd33f430100000c000040c1
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303cc3ef0c80f200f80fe
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 20524433327
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fd0ff40320f30001000030003300c1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc03e3cc8cf23fc833e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 20524433527
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd03040010c043c13ff3cfc0ff00fc00003c033f3ffc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ff8cfef3f8ffef0f803e30f80f230cbc320fc80fe
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 24748433207
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230c833203040fd000030000043fd
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0cc3f3fc803e0cf8f3f
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 25388433207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f83f200fbc3200c8c3203c8cfd0f040fd0c040000f000010307cfd
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccffefffbcfe03f8cfe0ff8c3f
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1324449387
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f400010000003c00cf300f01
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c30fe00ff8003e0c0cbf03200fc8f03e
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 3884449387
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f400010000003c00cf300f01
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c30fe00ff8003e0c0cbf03200fc8f03e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 7724449387
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14c30804000000220100007bb08040006eec20100017a618e00e980f7a440000000040000000f763800014ddd8e00e9dd77a44
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9800038274e27baef35d38aeebbcd001d7a6ef340070007bcd00007ba5c440006ee971100014c25c45d388007bcd
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38673) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25e984b2001d7a6269800200f74b200094ddd2c800700f79a600080001229d38800099e001c000269800753779a6
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x72ef4c4f74e27bd27b9d38aef49ee001c7bd313c0e99ef4de29c6775dd7480e980078de03a77a6e3780e9aef4de2
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686905710034) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686904697730) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a6ef4c5377baee03dd77a1ef45dd67bac0038000), (unpackWindows 4 3 5 0x3a6e9c40070000), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38673) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686905710034) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686904697730) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 10284449387
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b51201000000088040001f2c2010001dcb08040ea80f9b4c000000004000005bb9610000003e58e00eae579b4c
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3a80003827566bcaf35400266ddcd503aa0000e09d598007cd500007ca5c440007729711001c001f355d599f2bcd5
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38673) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3a80f95da00096ee52c800066da8ba00099b6ab180075bb9aa675660002a780070000aa6001c03e6a9800200f94b2
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1cbcdb55dd59af36af6001c7cdb55c04aaf36eea03aa001e7980eae6dd9e6012a7cdbba9d599f36af6
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970747377114) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872074) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19b7736d5bb9caf203e579b1f365e567cac0038000), (unpackWindows 5 3 5 0x1d5756600380020000), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38673) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970747377114) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872074) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 16684449387
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ee97110000bdb08040000009711000000088040e9ed7ba449c67b5ee9100001eec20103a775ee9100e980f7a449c6603de9100005d7b6380000000040000000f76380001b5ed8e2719dd7ba44
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74e2000267a338800099e9c660000e0a338af6bde503a60000e08002000048a001cbdaf795d389eebde58ce27baf7963388007bcd001c001ef35d388007bcd001c7baf795d38af6bde5
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49714961) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xecdd7b5d203b203dd74a71c80f75d2000975ed2ca338ed7b9ae000803dd2c80026d7b4b28ce375ee6ba33880f79ae74e375ee6b80076d7b9a6001c03de6980075d7b9a674e203de6b9d38ed7b9ae
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74e2bdd333e338af74ccf8ce27bd333c0071ef4ccf74e27bd333c0072f74ccf03a6bdae3b80e99eeb8ee9c667bae3b80e980078de03b3b5ed74a71ced7b5d29c66001e37a719af6b8ee
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687808026066) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879050662) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b5eeebd80f75ed67bac0038000), (unpackWindows 6 3 5 0x271981d38ce2e9c40070000), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49714961) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687808026066) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879050662) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 3884449587
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f400010000003c00cff00f01
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c30fe00ff8003e0c0cbf03200fc8f03e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 10284449587
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ca5c440007f2971100017e448040001f2c2010001fcb0804000000971103ab7fe6f300ea80f9bcc9d577fe6f3000000f9638000000004000005ff96109d5603e6f300000002201
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c03e6a980075ff9aa675660002a78002000048aaae60002a780070000aa65cea0000e09d59e6ffced03aa0000e0800266ffcd5aae6001f355d598007cd5aae79bff3b6b3a8000382
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879080149) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ab9bfe79804a9f37ff203aa001e79ab3adff95de9d56001e79a755e6ff9e6acea03e5779d59e6fcdd65cea03e577800266fcac600097fe52c800066fc8baaae79bf375973adff95de
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c7cdf95c0077f37e575cebfcdf8bd73a9f37e2facea7cdf8beb3aff37e2faae7fcdebfaab99f37afe75667cdebf973dff37ff2acf67cdffc804aff37ff2acf7fcdffc9d59ff37afe
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1597089480690) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537892018) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdff9bf2ffc80f9fe6e7cdc0038000), (unpackWindows 9 3 5 0x56755cea0755d59d573001d3aac0020000), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879080149) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1597089480690) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537892018) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 14124449587
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f400010000003c00cff00f01
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc30fe00ff8003e0c0cbf03200fc8f03e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 16684449587
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f032000c830323c3f40fc1003f7f0fd03c07f3fc0000433fc0000003c03cff000c1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fefcff83fff00ff8f0fefc3fbf03e000f8f03e0c3f833fe
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 20524449587
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3a79ae6bb000000022015ed79ae6bb27b5deb9aec03a77ae6bb27b5e6b9aec03a603deb117b580f7ac49ed603deb100005eb96380000000040000000f763800019ae58e17b5deb9aec
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36b8800099e74e2000267a719800038203a60000e097198000382000800012280070007bcddae2001ef340001ee971100015cb0804000000971100015ca5c45d388007bcd
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32424449) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3de6b95d65ed6001e379d3ddeb95d674f603dd75b6bddeb95d6daf79ae57580025eb94b200099ae52c800766b99a6001c03de6980075eb99a6000803dd2cb6bd80f75d6
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x71ef5ccf001d5cd733f6bdd735cafdaf67bd72bdd3d9ef5caf74f75cd72bd7b5d735de69ed75cd779a7b59ef5de603a6001e3797b59ef5de603a67bd77980e9d735de6
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2728780658910) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879050662) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae6f5c80f7ae6a7bd40038000), (unpackWindows 9 3 5 0x3a7bdaf6074dd38ed71001d3dad7b58000), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32424449) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2728780658910) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879050662) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 21804449587
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x25c440001ee971100007bb08040e9d737ac40000000880400066ec20176d75cdeb123b580f7ac403a603deb1000057376380000000040000000f763876d603deb123b5d737ac4
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74e2000267800700009a60008000122971980003829c660000e0b6b8800099e74e37ae6fb40075eb9beddae37ae6fb76b88007bcd00017ae5ce40070007bcd74e2001ef340e98000382
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107910929) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x76d77ae637a3b5deb98de8ed6001e37a71dd7375d676d6001e3780e980078de03b75cdd75971d80f75d69c7603dd75800257374b2001d5cde69800200f74b203b603dd75971dd7375d6
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c7bd733c00766f5ccf5c779bd72be71d9ef5caf03b79bd72be71de6f5caf03b67bd72bf6b8e6f5de674e39bd7799d389ef5de6001c7bd779b6b89ef5de6001d9bd779971d9ef5caf
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62779005150) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1880062374) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17ae6b9b80f7cdea7bd40038000), (unpackWindows 10 3 5 0x271dae3b03b6074dd38ed71001d1daddb58000), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107910929) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62779005150) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1880062374) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 23084449587
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304000103c04f3fc0000003c00cff3f3fc
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcbf03200fc80032003f4f0fdfc3f43032
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff803fe0cff8f0fe3c0fbf03e0c3fbf0fe
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffffffe03ff83ffe3fff80fff
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 108473227
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c03230c803e00040c1000000c03300fd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 108473247
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c300c8c3200f80c100f40cc000000c00040fd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 108473267
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c8c3200f80c100000cc00040fd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 108473327
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c103f43cc00003000330001
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03e0cf8cf230c83323cc8ff2
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 108473367
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c03e0cf8cf20cc8f323fc803203f43fd000400003303cc0304c32
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 7980473207
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83fd00c80c1000030000040fd
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e3cc8cf23fc833e
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 428473207
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c300f833e33c83323cc8ff200c80fd0ff400100003000304c32
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 556473207
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83c33fc8f3233c803e30c83fd00c80c1000000103f4332
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 748473227
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307ccc000300c3330001
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc03ec3f403230c83f3
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 748473247
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703df3300010003c0c3333001
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300c8c3200fbcf3
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 748473267
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c3040010000cccf333001
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03e00c8c3200f83f3
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 748473327
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c103f4fcc000030c3330001
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e0cf8cf230c83323cc8ff2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 8492473207
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3233f43fd3ff40c1000030000040fd
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e0fccff20cc8f3233c803e
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 4908473207
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21e6d48abbe20000e08002000048a02a20000e0af4780079c58dde001e7168f880003820014001e7140000009511000136a54440000002201000000004000001e6d1000001368880694780079c5
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de803ce8fd51b80f3a3fa52803ce8fd51b80077ce000003cdaaef4a00f3a3fbd28001df380a880f3bb6a528001df3800500008a6bd1e000227a377800089e001479b629a37a00077ce
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836691683486) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679b40038000), (unpackWindows 10 3 5 0x151bc6f4bd294a500a8c6efbd1f4a3c0050000), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836691683486) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 6188473207
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a31a0097a04955d68025e812400000002cc110000193cb3044031a0097a04975a4800097960000000008401000000000080000001d93c20031a4800097960000064f08401
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1000002c280315000007027515400001c08c55d0000070200c68024b3205a31a0092cc8155d440007655403150001d97568c54000765d5575a0092cc81
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 51539728725) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x75a8000092de8031500765d3e3157400074598c6a000024b7a31a30000954b9d68c0002552e55d4400005479a31500001d2600030000054b8000c1d93d52e
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x55d680007499dd68c00765a5700c680007499da31a0001d2673157401d9691c000c00765a5731a480000587dd6920000161f0000001d93cccc68c00765a57
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 462439128762627) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17676094218) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x1d91d93c00090001c0000), (unpackWindows 13 3 6 0xc55d55d69a31a00c69a31500c55d69231a49575175a30c68c000300000), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 51539728725) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 462439128762627) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17676094218) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 10028473207
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f433d3cf7f3d0c040c100003c000043c1
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83323ccbf3200c8c320ff4ffdfff7c32
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f833e3cfbf3e00f8c3e0fc8ff2ffcbc3e
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf03cc3f30ff8ffefff80cf
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11308473207
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0c040c100003c000043c1
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc32fff403230c8332
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0fcc3cf3f3cffe33fbcfe0ffbffe
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 12588473207
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f430103043c000000c000043c1
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0ffc3c3cf303fc0f0ccc3f3003c30f
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 16428473207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32fff7cfd3ff403203f40c10f0400100003c00c04cfd
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fccffefff83fff3f80fe33f8c3e0fc803ef0f83fe
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 17708473207
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c803233f7cfd30c80c10f0400100003c00c040fd
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f33ffbffe0ffccfef3fbc3e00f8c3e03f83fe
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 22828473207
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c323ff7cfd0ff7ffd03f40c10f0400100003c00c04cfd
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fccffefff83fff3f80fe33f8c3e0fc803ef0f83fe
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 24108473207
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c803233f7cfd30c80c10f0400100003c00c040fd
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f33ffbffe0ffccfef3fbc3e00f8c3e03f83fe
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 25388473207
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c803233f7cfd30c80c10f0400100003c00c040fd
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f33ffbffe0ffccfef3fbc3e00f8c3e03f83fe
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 431673427
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 431569467
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cd0f340320cf0001000030000f00c1
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c03e3cc8cf23fc833e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 431585467
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203343cd00c8001000003c0cf00c1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c03e3cc8cf23fc833e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 431593467
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83cd00c8c3200040c1000003c0cf00cd
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30c0cf03330c33e33c8ff200f8c03
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 431673467
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fd0ff40320cf0001000030000f00c1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf03330c3c300f833e3cc8cf23fc8c03
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 2991521527
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0007003c00004c0c00000000c0c0300003c
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030400c1c0304330100c07030130c073301
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cb0032003cb33c1c0f04c3c10cf040032
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03c30030c03f00fe000fb003e003f8c0fe
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 18351521527
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc100043013ff3cfc0ff3ffc03f0c3cf0f03c000000c000f0cfc
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff300c0fe0ff83f200c80f200fbc03
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 2991521567
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c10cf0403c1c0304c0c1c0f07000130007003c00000003c0000400c1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fcc03cc0fe003fb00fe0c00cc0f2000f800f2000cb0032c03cb003e
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 18351521567
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fc0fe03c803e300c0c10f04c3c000003c0004032
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 431521587
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c03e0cf8f0300c8001030403c00003000cf0332
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1775649207
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013300001c0040c00003000cc030c0
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f070c1cc04f010304cc1
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3eccc80f2c3cb0320cf733d00c8332
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3c0ccc3303f0fe0cfb33e03f8c03
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 3055649207
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc1c304f0103043c10c04001c0070c000000c03303301
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f300c0fec3f8f0300f80f2c3c80320cf733d0cc833e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 4335649207
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc04cc000000c0c300001
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f73c1c304cc10f04fc1
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb0f200fb33200cb0320cc80f2
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303cc03ccf80fec3f8f03
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 5615649207
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c07301330000100000c0c303001
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf73c1c304cc10f04fc1
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cf80f2c0c8332cccb0f2
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f303c3fb003300cf03
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 14575665207
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc03e00c80f203f83c100f40010003c000304c3d
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1775673207
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c004c010c070c00003000cc00001
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0403dc0f43c103070c133073c1
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec3c803ec0fb33200cb0320cc80f2
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303cf0303fb0fe300c0c3
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 14703665207
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f300c03f00f803203c80fe00f40c10f07c000000c000004c3d
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 17263569207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230c833203040cd000030000043cd
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc033fc803e0cf8f03
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 21103521467
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc0300fc0fe00f8c3e300c03203043c1000400003000fc0c040f2
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 751569367
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200f80010003c0000300c1
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 751569387
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33303403200f80010307c000000c00003000d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 751569547
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200f80010003c0000f00c1
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 751585207
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f80c10003c000004c0d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 8431593207
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c803e30cc0c10003c000004c0d
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 10991593207
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c803e30cc0c10003c000004c0d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 22511593207
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c803e30cc0c10003c000004c0d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 23791593207
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0fe03c803e30cc3c130340010003c000304032
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 751649227
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3d00c803e03300010003c0000300c1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 751649267
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403200f80010003c0003300c1
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 751649327
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c0cf033f0cfc03cc00003c000c0000c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33e30ccf3300c83320304c3d3cf403e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 751649367
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d0307ccc0004c3d0333c0cfc33f000003c00f300ccc
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff333cfbc3e0cf803e00c833230fbf3e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 751649427
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3d00c803e03f00010003c0030f00c1
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 751649447
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403200f80010003c0003f00c1
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 751649467
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300fbc3d00c8c3e0307cfc00040fc0003c0033f0c3d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 2031657207
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc100070010003000f000c01
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f03e03fb0fe00cb03230f40fdc3f403e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 3311657207
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070010003c0000040c1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e03f70fd00c80fe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 4591657207
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c0040c10003c0000070c1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803e03f70fd00cb03e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 5871657207
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403d33043c1cf070010307c000000c0000070c1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0fec3fb03300c803e30f40fdc3f703e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 9711657207
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c03e03f403203f83c100f40010003c000304c3d
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 10991657207
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00c803e03f83c130f40010003c0003040fd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 12271657207
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00c803e00ccc3d0f0403d00040003003c0003040fd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 14831657207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 16111657207
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3070010003c000007c01
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f7fc10f073c13f04c3d
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8032c0c8ffdf3f43fdcff7ffd
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ff3fe03fb0fe0ff8c33
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 17391657207
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff40320ff4cfdf3f4ffdf0f43c130f40010003c0003040fd
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff30cc3fefff80fe00fbc3ef3fbc33
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 18671657207
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f43c130f40010003c000307c3d
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc0fe00c803e0ff8c3f
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 22511657207
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23791657207
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 2031665207
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c3040010003000f003001
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03e00cb03200f80fe
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 3311665207
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fe00c803ec3f80c1c3040010003c00c004c3d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 4591665207
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03ec0c803e03f8c3dc304cc1c004000f0000010304032
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 5871665207
noncomputable def c325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040010000c00f003001
noncomputable def c325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c80f2c3c83fd00f703d30f73fd
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c325tll c325tlr
noncomputable def c325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ffb3fe00cc0fecfc8ff200fb0fe
noncomputable def c325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tll.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tlr.values = true := by
  decide +kernel
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325trl.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325trr.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 9711665207
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c03e00c80f203f83c100f40010003c000304c3d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 10991665207
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c330304c3d0003c000004032
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 12271665207
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe03c803e00ccc3d0f0403d00040003003c000304032
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part016

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def c329M : Machine 4 := unpackMachine4 14831665207
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c3d0003c000004032
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 16111665207
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f70c13307cc1c007c010003c0000040c1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfe30ccc3f03fb0fec0c803ec0f8cfe
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 17391665207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3ef3f4032f0c8c3df0f40010003c000304cfd
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f3ffbffe33fbcfe0ff8c33
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 18671665207
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff3f80fe33f8c3300c8c3df0f40010003c00030403e
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 22511665207
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3d03f40c10003c0000043c1
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe0fc803e03f8c33
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 23791665207
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c3d0003c000004032
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4591673207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c803e30cc0c10003c000004c3d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 16111673207
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c803e30cc0c10003c000004c3d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 17391673207
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc3ef0fbc3300c8c3df0f40010003c00030403e
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 18671673207
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fcc33f0cfc3f00c8c3df0f40010003c00030403e
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 23791673207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3303f83fe30fc3f230f40320304000f0000010f0403e
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 21359553207
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc370c10c3730d00070010000cc0f3000c1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3303cf0f300f8c3ef334032f0c8c33
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 879569247
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300cbc3200f80c1000030c0004ccd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 879569287
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304f0c000030ccc33f0c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cc03ef334032f0c8c3e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 879569327
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf032030c83fcd0f33433cd000c8000100304030c000000c0003c3030cd
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0ccf3f23ffc8f0f23ccc8ff323f3c8003e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 879569347
noncomputable def c344tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d38da96a4c74e366da932338d9b6a4c001d6a5a93233880f6a4c0000000040000700f6a4c74e203da93000759b6a4c
noncomputable def c344tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7b51ce400036cd73900014b35ce67198007b2500000008804000000b71103a6001ec940001ecd739
noncomputable def c344tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420443277900) c344tlll c344tllr
noncomputable def c344tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a67b52d140e9d2cdb459c674b36d140e9b6cdb4500014b51ce40e99ecdb459c667b36d16719b6cdb45
noncomputable def c344tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74e2000267a33480003820008000162a719d2d4b4503a6db52d16719b6d4b4503a74b52d15d348000382
noncomputable def c344tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686937025349) c344tlrl c344tlrr
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57493305) c344tll c344tlr
noncomputable def c344trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6a5a6d9d38d9b69b68ce366da6da33880f69b6001c00026b800700f69b674e203da6d800759b69b6
noncomputable def c344trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6a59b49d38d9b66d28ce366d9b4a33880f66d28ce36a5a6d800700f66d274e203d9b4800759b66d2
noncomputable def c344trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008126417334) c344trll c344trlr
noncomputable def c344trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a6db3636c0e99ecd8db9c667b3636c0e980078db8ce36a59b480e980004839c66000120e71980078db
noncomputable def c344trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c674b5236e719b6d48db03a74b5236e7199ed48db03a74b3636e719d2cd8db03a67b5236c0e9b6d48db
noncomputable def c344trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686962161883) c344trrl c344trrr
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008126416594) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291486) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acdb00f6a5a8db50f6a52cd6d9a7b340038000), (unpackWindows 6 3 5 0x271981d38ce2e9c40070000), c344t⟩
theorem c344tlll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlll.values = true := by
  decide +kernel
theorem c344tllr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tllr.values = true := by
  decide +kernel
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420443277900) c344tlll c344tllr (by decide +kernel) c344tlll_closed c344tllr_closed
theorem c344tlrl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlrl.values = true := by
  decide +kernel
theorem c344tlrr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlrr.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686937025349) c344tlrl c344tlrr (by decide +kernel) c344tlrl_closed c344tlrr_closed
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57493305) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trll.values = true := by
  decide +kernel
theorem c344trlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trlr.values = true := by
  decide +kernel
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008126417334) c344trll c344trlr (by decide +kernel) c344trll_closed c344trlr_closed
theorem c344trrl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trrl.values = true := by
  decide +kernel
theorem c344trrr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trrr.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686962161883) c344trrl c344trrr (by decide +kernel) c344trrl_closed c344trrr_closed
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008126416594) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291486) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 879569367
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c80c320cf343fcd000c800c10c3340f0c00000030c000043ccd
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0ccf3f23ffc8f0f23ccc8ff323f3c8003e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 879569427
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff343ccd0cf340f0d00304030d0c3340f3c0ff00033c0f30000000300030c00cf000001
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f330f0cc3333030f8fff2000f830333f3c8ff323c3c8fc323c0c80c323ccc8f3f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 879569447
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33f0c8ccd00c803ec307001030733c000033c0004cc1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 879569487
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc3ef0c803e30cfccd0304ccdfcf00000cf0f3c0004032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 879569547
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3340ccd0f334f0cd0330430cdfc3340c01fccf000010ccf0000000c00033c3ccf000c1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cff0f30f3cff033fccf830330c3cc033e3c0fbf03e00cc800323c0cbf032000f8f33e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 879577207
noncomputable def c350tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ed463100007b3d8c40003ecf63100014b3d8c40c98007b250000000040000000022010000002d8467198007b25
noncomputable def c350tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3267b52d140c9d2cfb459c674b3ed140c9becfb4500014b518c40c99ecfb459c667b3ed16719becfb45
noncomputable def c350tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65881649) c350tlll c350tllr
noncomputable def c350tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1967da93593880f6a4d8ce203da936719d2d4b450326fb52d16719bed4b4503274b52d1400600f6a4d
noncomputable def c350tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64e2000267a33480003820008000162a338da96a4d8ce367da9340065a96a4d64e36a5a9359348000382
noncomputable def c350tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733247855181) c350tlrl c350tlrr
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686937025349) c350tll c350tlr
noncomputable def c350trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196a5a6f9938d9f69be8ce367da6fa33880f69be001800026b800600f69be64e203da6f800659f69be
noncomputable def c350trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196a59f49938d9f67d28ce367d9f4a33880f67d28ce36a5a6f800600f67d264e203d9f4800659f67d2
noncomputable def c350trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733248510398) c350trll c350trlr
noncomputable def c350trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x326fb3e36c0c99ecf8db9c667b3e36c0c980078db8ce36a59f480c980004839c66000120e71980078db
noncomputable def c350trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c674b5236e719bed48db03274b5236e7199ed48db03274b3e36e719d2cf8db03267b5236c0c9bed48db
noncomputable def c350trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686970558683) c350trrl c350trrr
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733248509906) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291486) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb00f6a5a8fb50f6a52cf7d9e7b3c0038000), (unpackWindows 6 3 5 0x271981938ce2c9c40060000), c350t⟩
theorem c350tlll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlll.values = true := by
  decide +kernel
theorem c350tllr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tllr.values = true := by
  decide +kernel
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65881649) c350tlll c350tllr (by decide +kernel) c350tlll_closed c350tllr_closed
theorem c350tlrl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlrl.values = true := by
  decide +kernel
theorem c350tlrr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlrr.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733247855181) c350tlrl c350tlrr (by decide +kernel) c350tlrl_closed c350tlrr_closed
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686937025349) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trll.values = true := by
  decide +kernel
theorem c350trlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trlr.values = true := by
  decide +kernel
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733248510398) c350trll c350trlr (by decide +kernel) c350trll_closed c350trlr_closed
theorem c350trrl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trrl.values = true := by
  decide +kernel
theorem c350trrr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trrr.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686970558683) c350trrl c350trrr (by decide +kernel) c350trrl_closed c350trrr_closed
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733248509906) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291486) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 879585207
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc03e00cbc32333400000040c1f337c3e
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 2159593207
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c1cc040c1c30700130040c000030000004301
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f03f8c33303c0f200fb0323334032f0cb03e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8559593207
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc323ccc8f0320ff340032030c830cd0f3340001000000c000030433cd
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0f0cc33330fccc003e030f8f3f23c3c8fcf23ffc83033
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 879649227
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfd00cbc320f30001000000c03300c1
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 879649427
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300cbc3200f8cfd0304c3df0f7cfd
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 879649447
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300cbc3200f80c100003fc0004cfd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1071521327
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3300c800103040cc00003000f30332
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2351521347
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f010c073010304001c0040cc0003000c330c01
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0f80fec3f80f2c3c8032cf04fc1c0c803e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3631521347
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100000ccc330301
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c3303cb0f2cf04fc100c803e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4911521347
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c13c040c1c3070010c070cc00000cc0007301
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f03e03fb0fe03cb0f23f04032c0c803e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 16431521347
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc10304f01fc070c10c07001f0070cc00000cc0007301
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fc0fe00fb03ec3fb03203cbfc1cf04fc100cb0f2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1071521367
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc0c100c83cc00000cc0004332
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 2351521387
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4c0cc03330cccc03300ccc000000c0003030000cc
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0730c100f0433c1ccc0400c1cc00403010cc0430c1
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f8c03e003f8c0fe033c8ccf2300c800f2303c8003e
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c33330c0cf303300ccf3333
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 4911521387
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc04cccc00004c0cc000000cc0003300ccc
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c80032300c833c10c30730c100f0733c1
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f8c0fe033f8c03e033c8ccf2000f800fe
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3333cc0cc03330cccc300f
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 16431521387
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d36b691e6c74f6a6b5ada64001d301e91e6c74f6a3b5ada6474f6a01dada6403aea3b5ada6403aea6b5ada6403aea000eda640000e6b691e5c74f6a00007a640000e00007a4c00000000001000000001e9110000000a47911000000e3b691e5c03aea01dada64
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x74f6a00000c9e0000401e9148a00004a479148a03a7b6b69157103a7b3b691571001d76b691571000040000048a001d701e91571000008f22971103a7b000075510000000009711000003d222201000008f222201000003d229711001d73b691571
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 8705) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d76b5b48ab001d73b5b48ab03a7b3b5b48ab03a7b000f48ab001d3000003839ed5900000383001d701db48ab03aea6b5b4cc603aea3b5b4cc674f6a3b5b4cc603aea01db4cc60000e01e919a60000ea47919a603aea000f4cc674f6a01db4cc674f6a6b5b4cc6
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x9ed596b5ad6d39ed593b5ad6d375d596b5ad6d39ed5901dad6d39ed59000ed6d375d5901dad6d375d593b5ad6d375d59000076d30000e3d23cbcf0000e6d23cbcf001d3000f4dc700000000f48bb000006d23c8bb001d36d23cdc775d59000ed6d3
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64301756532907) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60129544614) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x6d23c6b5b43b5b401db4000f4a47916b6913b69101e916b5ad3b5ad01dad000ed0000700000), (unpackWindows 7 4 5 0x3a7b001d7001d30000e74f6a03aea00000), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 8705) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64301756532907) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 3) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60129544614) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 18991521387
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00000c00333ccc
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0fc803e0cf833203043c100c80f2
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1071585427
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc0d00c803e03f00010003c0030f00c1
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1071649427
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3d00c803e03f00010003c0030f00c1
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15151521527
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffc3fff0f3fc00ff033fc03ff000fc0c3f00fc00000003c03c0f0f0fc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc303300ff80ffe0c3fc03f203fc80fc103c0400c1000c8003e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 17711521527
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4275cd72d000000f5740042603d72d16d5d735cb49b575cd72d2136e6b9aac5b5603d72d21369eb9aac00000000401ab69eb9aac6adb9ae6ab26d580f5cb4
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ea981100019aa60440001eae20100019ab880400000098116ada001eb721368007adc0020001eb300081eb9acc00219ae6b300000002201
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91445056) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ab6d7355e684db5cd579800257354ba6ada03d579a13680f55e6002003d669800857359a66ada0002e7a1368000b9e0020000269800200f54ba
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26d5e6b96d704279ae5b5e6d59eb96d704267ae5b5d6d5e6b96d79b56001db5c10980076d75b6e0000e0e6db80003835b56001db5d6d59eb96d7
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71269614467) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872074) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x335c9eb9ae6a03d40038000), (unpackWindows 7 3 5 0x84c008426d6adb36ad6d58000), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91445056) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71269614467) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872074) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 18991521527
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100c8301fff00010307cfc0ff00fc00003c033f0ffc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc0fe0fc803e0ff8c3f
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 2351521547
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c3f0001000300003f3001
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803ecf04fc100cb03e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 3631521547
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e3f0403203f83c103070c1000400003f30fcc0073c1
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 4911521547
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c1330400100000fcc3f3001
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03e3f04032c0cb03e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 16431521547
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f040c1c304cc1000700100000fcc3f3c01
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c33c0c803e3f07fc100cb03e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 17711521567
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf80fc1000c803f2fc3f000010000000fc3c3f000c1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff0330c3fcf0ff3cffbf3fefc0f803fe0cff83033
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 18991521567
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f83c100c83f2f3f000100000fc33f00c1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 2351521587
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f04003203c04cffc0000400c130ff0c0fc00ff0c03c000000fc0003f00ffc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c3ff30cfcc0ff30c33c30330c3cc03fe03fc8003e03ff803f3
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 4911521587
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc133ff0000103c04c0fc000000fc0003f00ffc
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe03fc8003e300f8c032cc3040fc1000c803f2
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fcc33f3ccfcc303330ff80ffe33ffb3033
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcffcf300f0c33c33cf
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 15151521587
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04fffc000040f01003f0f0fc000000fc03c0f0f3fc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f30c3fc33ff00ff80ffe00fc80ff2000f83033
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 18991521587
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f203043c100cbcfc00040fc00003c033f0301
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc3303f83fef0cfc3f
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1135569207
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3300c80cd0f3400100003000304332
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 2415577207
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf070c13c040c13304c010c040010003000c007301
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0f80fec3f80f2c3c803203370cdc0c803e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 15215577207
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03f8c3303c80cd00c803e00340c10f040010003c000c04c0d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1135585207
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc3cd00c80c100000010334332
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1135593207
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330cc83cd00c80c10000001033403e
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 3695649207
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fdcf04fc103070c10f0703d
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f200f833e03cb0f2cff40320cc83f2
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf30ffb3fe30ccff3
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 4975649207
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0100070010c043c0cf030c000000c03300fc0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fdcf04fc1c304cc10f0433d
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3f200fb03e03cb0f2c0c8332ccc83f2
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0f30ccf33c3f83fecff8cf3
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 6255649207
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2415657207
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c004c01000300000040c1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803e03f70fd00cb03e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 15215657207
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 6319569207
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c304c010304cc100073003c00c0000030000c03001
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc803e0fcb0f233cb3f2cccb0320ccb3cdc0343cd00c80f2
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 6319649207
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff233c80f2c3c83f200c83fdcff433dcf04fc1ccf4332
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf33ccc333cccc0f3c0cf3fe00cf0fe0cf80fe0ff8c33
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 15279585207
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c0d0003c000004032
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 15279593207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc3300fc0fe03c803e00ccc0d0f0400d00040003003c000304032
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 15279657207
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 15279665207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c3d0003c000004032
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 2543521527
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1c00403c00040c00003000c300c01
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30cc0fec3f8c0f00f80f2c3c8032cf04fc1c0cb03e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2543521567
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f07001300403c000300000040c1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0fe30ccc0f00fb03ec0c80f2c3c80fe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3823649207
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c3070010c070c000000c00007301
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0fe30ccc0fc3c803e00f403203c80fe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8943521207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f80320cc80010000300030433e
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15343521527
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffc3cff003fc0cff00ffc0c3f0f03c003f00fc00000003c00c0f0f0fc
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff003fc0ffe0c0cc30ff000f803f203fc80fc103c0400c1000c803fe
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 21743521467
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf80f20fc83c10c040c100cbffc0ff0ffc33f00000f000fcf3f0001
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff30ffc3f33fcc333ffbffef3fbc3e03f8cfe0ffbc33
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 127665427
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040fc000403c0000c00f000c3c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe030c0f200f4c3d00c803e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 127569467
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c1033433c000030000f0001
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8cf230c83323cc8ff2
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 127585467
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03e0cf8cf20cc8f323fc803203343cd000400000f033c0304c32
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 767585287
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334c00d003040cc100334330cccc30300c000033000cc0300001
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f300cf8c033303cc3332ccccb3032000c8303200cc8003e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 767657287
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03ec0f403200fb033
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 767673287
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307c0c0000c003030001
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c0f403200f80f3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 767585427
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303403200f80010003c0030f00c1
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 767569467
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340c133343cd0cf0f3c000030030f0001
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff200f833e33cbcf2f0c8332fcc8ff2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 767577467
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3430d33340010000c3c3cf00c1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cfbcf2f0c8332fccbff2
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 767585467
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc03e0cfbcf20ccbf32ffc80323334fcd000400030f0f3c0307c32
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 15039585207
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c803e03cc0c10003c000004c0d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 21439521387
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf83f200f83320f0403203c83013f30001333000003000cc0f300c1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fc3f33fcc0f30ff833333cfc3f
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part016
