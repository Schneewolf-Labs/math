import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c584M : Machine 4 := unpackMachine4 10254860667
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100000334a05f7cb6ab7b42bd20000a072f480002817df20009ed000280067b400000000401e928000100000a0000c20002b6ab7b4
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7df2b6d56f400289b55bd7df226d56f4002adb55bd0000daada54057804daa52bd20009a572f4800269500000019a56f97804daa5
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89576065) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15e26d60bb2fbb6ab6e5be5e0001228057800049a015f55b6b76f97d56daddcbee0137324afbd56dcc9cbef55b7324afbb6ab6e5
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcbe155b655caf8004d957cbe0013655caf8556d957be5e26caf08057adb2bc2015eb6d60baf97adb582e015e26caf0af97adb2bc2
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270493558830) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754706603209) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b6a26d6ab6804d6d5600180010000), (unpackWindows 9 3 5 0x3ef9cbee57def9780afcbd257a40028000), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89576065) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270493558830) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754706603209) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 14094860667
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26f48002695000155b4a04af4800269500000008a04af480002819bd20000a0400000cd2812beedaadf9000280067b4000adaaded0002800030800000000401e9280001007c260009ed2efbb6ab7e4
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ef8004d9d77dde26d60b8af8004d9d7015e000126aef836abccd84de000122805789b582e7ddf55e6f05f0989b55bd015f55e6f06137804daa50000daada54057804daa5000a26d56f4af836abccd
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26261) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x4da804d6d5600180010000), (unpackWindows 12 3 5 0xbbee57ddf09ddf02be0fbbe13780af9bd257a40028000), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26261) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 23054860667
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10fff00031fc0c4303c000003000fc00033fc
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fdfc3f403fd0cff430fd000f4f03dfc0f4f0fd
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f23c3cbf0f23cfcbfffd03ff43ffd3fff4f032
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc0fff0ffcffcefffc8f0ce3cf3bc03f
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1326860667
noncomputable def c587tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c64b6ddeb1f1c89b57ac7c6466ddeb1f1c99b77ac7c640000c21f19000031800000000401e928000100000a0000c21f1c8000318
noncomputable def c587tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22817c64dbaded0af4800028193d20000a04002b6ab7b47c640009ed000280067b47c640019ed0002b6eb7b4
noncomputable def c587tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2138002126764) c587tlll c587tllr
noncomputable def c587tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa26d56f400036eb695015e0136a96327804daa593d20009a540000006695000155b4a040005d6d2812bd20009a5400036ab695
noncomputable def c587tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x239780cdbc57c72b6dd6f405780cdbc58c9e0336f14002adb75bd000a66dd6f5f1919b75bd7c7266dd6f5f192db75bd
noncomputable def c587tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137024845245) c587tlrl c587tlrr
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 840321) c587tll c587tlr
noncomputable def c587trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93e2dbaf3264f8b6abcc9cbe2daaf324af8b6ebcc993e2001b3272f88006cc98c9f75b6f16397dd6dbc52be2001b324af8b6abcc9
noncomputable def c587trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2327800049acbe2dbadb96327800048a015e0001268af8b6eb6e52be20019b964f880066e5cbe20019b964f8b6eb6e5
noncomputable def c587trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3502737636553) c587trll c587trlr
noncomputable def c587trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2397dd6d8de8c9e033637a39780cd8de8c9f75b637a327adb78ae015e66de2ba32799b78ae015eb6de2ba397804d8d6
noncomputable def c587trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f8dd6d95f2be2033657e4f880cd95f2be375b657f2f8b6eb93793e2001a4df2f8800693793e2dbae4dcaf8804d957
noncomputable def c587trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3502680058167) c587trrl c587trrr
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23498283182) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23586069445) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6dccdb89b5bada0334026b6eb6d5600180010000), (unpackWindows 12 3 5 0x7c72f8cb2f8c9f12be31cbe32780af93d257a40028000), c587t⟩
theorem c587tlll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlll.values = true := by
  decide +kernel
theorem c587tllr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tllr.values = true := by
  decide +kernel
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2138002126764) c587tlll c587tllr (by decide +kernel) c587tlll_closed c587tllr_closed
theorem c587tlrl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlrl.values = true := by
  decide +kernel
theorem c587tlrr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlrr.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137024845245) c587tlrl c587tlrr (by decide +kernel) c587tlrl_closed c587tlrr_closed
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 840321) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trll.values = true := by
  decide +kernel
theorem c587trlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trlr.values = true := by
  decide +kernel
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3502737636553) c587trll c587trlr (by decide +kernel) c587trll_closed c587trlr_closed
theorem c587trrl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trrl.values = true := by
  decide +kernel
theorem c587trrr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trrr.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3502680058167) c587trrl c587trrr (by decide +kernel) c587trrl_closed c587trrr_closed
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23498283182) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23586069445) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 2606860667
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x228100000334a04af480002817cf6dbadf11f3db72b7c4dbd20000a04002b6eb7b4000adcaded0002800030800000000401e928000100000a0019ed1f3d80027c4
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x289b75bd7cf626dd6f5f3a36eb8b59ede0136e95f3a00028b57ce8dcae2d400036eb6950000dcada576f48002695000195b4a04af4800269500000019a54057804dba5
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97964673) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf9b6eb6eddbe6dbadbb4af9e571dd12be775c77476f9dd71dd1dbe795c77467b7e56dccd2be601477467b7dd6dccd7cf6b6e56f4057dd6dccd015f95b73376f98051dd1
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf9e56da67dbe795b699caf9dd6da672be6013697f6f9804da5fdbe775b699e7b789b79ae015eb6e66b8057800049adbe6dcadbb67b7800048a015e26de6ba7b7adb99ae
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754227263213) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719033789) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16dc89b7cadb75b4026b72b6dd600180010000), (unpackWindows 9 3 5 0x3e7bdbe657ce7b780afdbd257a40028000), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97964673) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754227263213) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719033789) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 7726860667
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf0f33cfccf0ff3c0c0f0f03c000003000fc003f03c
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f03dfc0f430fd003c40ff10fff00031fc0c4003d
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8fffdffff4f032fcff40ffd00ff433fd3cff43ffd
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc03ff0cffcf3cf3fefcfcbfff23c3f8fffe
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 9006860667
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4aeb69500000019a5400036ab695000175b4a0400000cd281000155b4a04af480026952bd20000a04002b6ab7b4000b2baded0002800030800000000401e928000100000a0019ed00000002281
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2be2d94a57caf8ca5295f2be2013655c057b6578ae015f295e2b8af889b295f015e0001268057b652bc5015f294af14002ca575bd000a26d56f4002b6575bd015e26caf1405789b58ae
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488420517) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x94aed95c4daca526ca426c8026caeb6d5600180010000), (unpackWindows 4 3 5 0x15e57a40028000), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488420517) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 14126860667
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf480002819bd20000a04002e6eb7b47c66daadf91f19e6eb7e47c660009ed000280067b400000000401e928000100000a0000c20002b6ab7b4
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2337804daa5000a26d56f400036ab69500019bada54057804daa52bd20009a566f4800269500000334a04000556d281000175b4a040000006695
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26f8e6ebccd8cde0001228af8b6abccd9be2daaf334af8e6ebccd8cdf55e6f14057dd79bc5000abcdd6f5f19af375bd015f55e6f16337dd79bc5
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9be375e677caf8d5799df9be355e677caf8dd799df8cdebcde2b8af8804d9d7015e26d62ba33789b58ae015ebcde2ba6f8804d9d7
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488103578) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137159062973) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ebcd5795e6e26d4026e6eb6d5600180010000), (unpackWindows 9 3 5 0x3e339be257c633780af9bd257a40028000), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488103578) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137159062973) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 15406860667
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03d03fc4003dfc0f7f0310fff000310c0f000000c003f0000cff000f1
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff3fff8f0fe3cffbf03fffff43ffd3fff7f3fd0cff4f3fd03ff4f032
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 21806860667
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03d03fc4003dfc0f7f0310fff000310c0f000000c003f0000cff000f1
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff3fff8f0fe3cffbf03fffff43ffd3fff7f3fd0cff4f3fd03ff4f032
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 23086860667
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c43ffc000c4303c000003000fc00033fc
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4f0fdfc3f7f03d03fc4003d3c0f430fd
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fbfffd3c0c83ffd3cff7f3fd03ff4fffd
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff0fffcffffffe3cffbf3fe3fffbf03f
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 69580667
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 72780667
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf0f0cfcf3f3c0000030003000c3c
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f03bcceff3bffd0ff73fd3ff7c32
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 75980667
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f3f0ffcfff0c3cf0f0c000003000f000cfc
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff133c7cf1f0c40f1c3c43f1
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c3cecf3bfce033b0ce003b00ef03bcce
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 88780667
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21e540004a4d795000126bca0400000022810000043ca0400055af281000b59362f000280088bc000b29362f00028000408000000004022b300001008aee0001020002bead8bc
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16287d64d8b1580003030163594a4d805880005a20163294a4d8058beb2936000a87d5b14002d6526c5000afac9b14058810faad0000fab5e54b158002b99000b2949b14b1580087dd
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90494869) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x10fabeb2aca52948087beadac9b29340040000), (unpackWindows 4 3 5 0x16258ac0028000), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90494869) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 91980667
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1402935db001de4db61c4000014000a5d3000054db3d74c5cd840000282001de00a61c400000000000801734800000200000140000282001de60a61c40
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x182936c7400002936c50100000000a4c5400004db3d3150000000021404000000a4c50100784029829c001e160a60a700078536d829c000006cf4c501
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23096252268) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1b610505800076d8293850000184141c080000298414160001db61c85e455cd000293850055c02936cd400052936cf5d0001ca61c85e4000729829385
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1db610794c00054db6105e157340000200c000729841e530055db60a6138000500a6105e0055ca4db60f801570002984e0055ca60a6138000560a6105e
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1473173785898) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94338956697889) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xa4db4db61829800a61829300a4db6102984136cf6d828a60a000280000), (unpackWindows 5 3 6 0x157157340007000140000), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23096252268) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1473173785898) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94338956697889) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 101580667
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c40f100c4ffcfff0c3133f0c3cf0f0c000003000f003cfc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc03f0fbffdf0cbcfe0ff4cfdf3f7c3d00f4c3d03f4ffd
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 104780667
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f7c3100c4c3103c4c3c33f0c000003000f000ffc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc03f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 107980667
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f7c3100c4c3103c4c3c33f0c000003000f000ffc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc03f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 117580667
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f130c7ffc00c7c31f3f0c3c33f0c000003000f000ffc
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fc3efff7c32f3fbcfd0ff40fd30f7c3d33f4ffd
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 120780667
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f7c3100c4c3103c4c3c33f0c000003000f000ffc
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc03f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 130380667
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbc0300f4cf1f3c703d03c4031c0c4c3c0000c00f0f30f1
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 453580667
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 456780667
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3c3c0000c0030f0cfc
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcceff3bc32cff4ffdfff7c0e
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 459980667
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303103c4ffcfff0031f0f0cfc0000c0030f3cfc
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3dcfc4ff133c7cf10fc7ff1
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3ceff38c03c33bccec03bc0e03383ce
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 472780667
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310c3f03cfc0cff0303c0000030000f0003c3c
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf43c3d3f0f4303d00fc40ff1000f4f03d
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e3c0c8fc323ccc83cfd003f430fd033f403fd
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30ff303fc30ff0033cc38f0ce3f33bfc03
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 475980667
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfd3ccf430fd3c0f40ff1000f4fc3d000c43c3c0cff03c000000030000c0f000f1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcc3fcc0ff0c30f00c3003fc00ffc033c3380c0e0cc38fc32000c8f0323ccc8fcce
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 485580667
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc03f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 488780667
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00fc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 491980667
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40f10fc403d33f0ffc0000c0030f0031
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ef3fbffe3ff7ffd33f7cfd0ff7c32
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 501580667
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d00c40f10fc7cfc3ff0c3c0000c0033f3ffc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00fc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 504780667
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40f10fc403d33f0ffc0000c0030f0031
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ef3fbffe3ff7ffd33f7cfd0ff7c32
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 517580667
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 520780667
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0ef03b03df3c403df0cb0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 533580667
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef00fc3200f4c32303bc3c00c403c0000c0030f00f1
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 536780667
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00efc00c00fd000f4303d3c0c80031003c4303c0000030000c3f003f1
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 549580667
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fc3ef0c8c3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 552780667
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0330fbc3ef3f8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 565580667
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc3203c403d30f8cfcf3f0c3c0000c0003f0031
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 568780667
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f10fc403d33f0ffc0000c0030f0031
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ef3fbffefff7c32f3f43fd3ff4c3e
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 3138380667
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303f03df3c403df0cb0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8258380667
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3200f4c32f00fc3c00c403c0000c0030f00f1
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 709580667
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 712780667
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcceff3bc32cff4ffdfff7c0e
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 715980667
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7cfc3ff3ffc30f3c3c0000c00f000cfc
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c8ffdfff4032f3f43fd03f70fd33f73fd
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3ceff38c33c33bccec03bc0e03383ce
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 728780667
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x879500012935e5400049af28100000008a04000010f281000156bca04002ca4d8bc000b59362f00028000408000000004022b38000100000a00222f0002dead8bc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x588af59362c560000e0c058d65293601620001688058ca5293601637aca4d8002d6526c5000b7ac9b140588057aad00017ab5e54b158002b9d000b2949b140028af56c5
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90494869) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15c57adeb2aca5294af56d64d949a00200010000), (unpackWindows 4 3 5 0x16258ac0028000), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90494869) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 731980667
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1573400028494000085b3d3150000187216c7400007216c501000000293140400006cf4c50100000000a4c54000561c8576c00014000a5d30000585b3d74c0077e16d871000000000002005cd2400000800000500000a080077d87187100000000008501
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x771841f53157340000240c00076d841f530055db61c6218000585b6105e00015871841780157718718860055c000034a800006d84141600001c610505800077187217d00014285b3d7400076d87217d0000184141c0801570a16d83e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1473176427317) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1872100285c61c6d870285b61c6216d871841b61085b3c000a000080000), (unpackWindows 5 3 6 0x157157340007000140000), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1473176427317) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 741580667
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 744780667
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 747980667
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f403103c43f130f0cfc0000c00f000ffc
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 757580667
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403dfff003103c4cfcf3f3c000000c0030f0ffc
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 760780667
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f403103c43f130f0cfc0000c00f000ffc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 773580667
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 776780667
noncomputable def c637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c7c3103c4cf1
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c637tll c637tlr
noncomputable def c637trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c637trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcceff3bc32cff4ffdfff7c0e
noncomputable def c637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c637trl c637trr
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tll.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tlr.values = true := by
  decide +kernel
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637trl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637trl.values = true := by
  decide +kernel
theorem c637trr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637trr.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c637trl c637trr (by decide +kernel) c637trl_closed c637trr_closed
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 779980667
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7cfc3ff3ffc30f3c3c0000c00f000cfc
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c8ffdfff4032f3f43fd03f70fd33f73fd
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3ceff38c33c33bccec03bc0e03383ce
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 792780667
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ace0009e540000008795000126bca0400000022810000043ca0400055af281000b7ab62f0002ca4d8bc000b59362f00028000408000000004016728000100000a00222f22b38000281
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162fbd64d8b1580003830163594a4d805880005a20163294a4d8058deb2936000b7ac9b14002ca526c5000b5949b14b15804fb9d00015935e540005ead795016227deab4002bef56c5
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77911957) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x13eefbd6f59565294a4013ef56d64d949a00200010000), (unpackWindows 5 3 5 0xb12c57159c0028000), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77911957) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 795980667
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x50938d76c00015c4e35db0785f4dc4dc601e17db7137180785f4e36dc6000014000a5d3000058db3d74c0000000000800d245000002000001400002820785f0024dc60
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x55c24e36cd400008db3d31500001c4e36c7455cd0024e3250000138db14057349000093150000000021404000000a4c50100001b3d31404000000029315
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408232346518785) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4d84141600001b610505800074dc4e3850001db7138e140000610507020078424dc4df401e17137137d00785c4d87d0401e18db61f410001538db3d7401e18db7137d
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1db610854c01576dc4d88e157340000240c00074d8421530001636d8417801570024d88e0055d38db60f800050936105e00015c4d8417801574dc4d88e
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1473173785898) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2066033811265) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x7138c24e38db71c4dc0937138db8db61c4d809361b7134dc4c00936d84136108db3c000a000080000), (unpackWindows 7 3 6 0x1e10055c55cd5cd240007000140000), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408232346518785) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1473173785898) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2066033811265) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 805580667
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc40313ff3ffcf0c7c3c33f3c000000c0030f3cfc
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cfc3efff7c32f3fbcfd0ff40fd30f7c3d33f4ffd
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 808780667
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 811980667
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 821580667
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f7c31fff003103c4cfcf3f3c000000c0030f0ffc
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 824780667
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
