import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1723M : Machine 4 := unpackMachine4 11084165587
noncomputable def c1723tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x480eb7d4025803adf520c82dfb940bb20001e5012c82dfb940bb20b7ee50009600079404b20001e500000000b794000000004000003f07100000183ade520c80007940
noncomputable def c1723tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1203caac409600f2ac1bdd8fdadf50000000228100018388a061063f6b7d44dd8fdadf52f7600eb7d44dd803adf5217600eb7d40258fdadf521763f6b7d4
noncomputable def c1723tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269354309588) c1723tlll c1723tllr
noncomputable def c1723tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800058a000afc1d6299080000382bdd8fdcab052c800003820000b7e0e0a1063f72ac14dd8fdcab06f7600f2ac14dd803cab0617600f2ac10258fdcab061763f72ac1
noncomputable def c1723tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdd8001e0b80963f0782e8418001e0b9376000782e85d8001e0baec82df881e025800020b92c82df881e8320000207aec8000081e8320b7e2078096000782e
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290637674526) c1723tlrl c1723tlrr
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269354339009) c1723tll c1723tlr
noncomputable def c1723trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x137b80eb63e85ee03ad8f809b80eb63e001203ad8f990800eb63e842e03ad8fa1762dfb82ebdd8b7ee0baf763f0782e4dd8fc1e0ba1763f0782e4dd8b7ee0b8004800b63e
noncomputable def c1723trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85eefdad8faf7bbf6b63e026efdad8fa10bbf6b63e4deefdad8f937be0eb63e85ef83ad8f809be0eb63e001383ad8f990860eb63e842f83ad8faf7be0eb63e
noncomputable def c1723trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968149566) c1723trll c1723trlr
noncomputable def c1723trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75bf09c0049d6fbb3bb2075be1b8000016f483000075bd20e0caadfb5cabb2ab7ed72aeca80075ca4b2a001d72a0ca80075ca4b2ab7ed7299081d6fde2
noncomputable def c1723trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85efb5beecef7bed6fbb3026fb5beece10bed6fbb34defb5beecef7b9d6fbb30013b5beecd37b9d6fbb3026e75beece10b9d6fbb385ee75beecd9086d6fbb3
noncomputable def c1723trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720165268403) c1723trrl c1723trrr
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473308106) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269419436078) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16fdadf83adefdaf07580eb0016fc1c0038000), (unpackWindows 16 3 5 0xbdef0bdd37bc217026ec842ec841904b217bb217626ec841804b00048000), c1723t⟩
theorem c1723tlll_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tlll.values = true := by
  decide +kernel
theorem c1723tllr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tllr.values = true := by
  decide +kernel
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269354309588) c1723tlll c1723tllr (by decide +kernel) c1723tlll_closed c1723tllr_closed
theorem c1723tlrl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tlrl.values = true := by
  decide +kernel
theorem c1723tlrr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tlrr.values = true := by
  decide +kernel
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290637674526) c1723tlrl c1723tlrr (by decide +kernel) c1723tlrl_closed c1723tlrr_closed
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269354339009) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trll_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trll.values = true := by
  decide +kernel
theorem c1723trlr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trlr.values = true := by
  decide +kernel
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968149566) c1723trll c1723trlr (by decide +kernel) c1723trll_closed c1723trlr_closed
theorem c1723trrl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trrl.values = true := by
  decide +kernel
theorem c1723trrr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trrr.values = true := by
  decide +kernel
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720165268403) c1723trrl c1723trrr (by decide +kernel) c1723trrl_closed c1723trrr_closed
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473308106) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269419436078) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 12364165587
noncomputable def c1724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4031c0c4ffc0ff33fcfff0cfc03f30fc0f0000003030c0cf03cfc
noncomputable def c1724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff200383f233cbcf23fcbf320cc8f3230c8f31fcc4032f0c80f2
noncomputable def c1724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1724tll c1724tlr
noncomputable def c1724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccccc3300cf033f0ccfce0f3b3ce333b30e033b0cef33bfce
noncomputable def c1724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3ff0fcc3cf0f0f3fc0fc03cc0fffcc3f3cfccff3003c30f
noncomputable def c1724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1724trl c1724trr
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tll_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tll.values = true := by
  decide +kernel
theorem c1724tlr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tlr.values = true := by
  decide +kernel
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1724tll c1724tlr (by decide +kernel) c1724tll_closed c1724tlr_closed
theorem c1724trl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724trl.values = true := by
  decide +kernel
theorem c1724trr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724trr.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1724trl c1724trr (by decide +kernel) c1724trl_closed c1724trr_closed
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 14924165587
noncomputable def c1725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3cfc0ff33fc03f30fc00000c0c300cfc
noncomputable def c1725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2fcc403230cb33100c70310cc4f31
noncomputable def c1725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1725tll c1725tlr
noncomputable def c1725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383cec0380ce3fcbff2003b0ce
noncomputable def c1725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3ff383f3cfcfff3
noncomputable def c1725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1725trl c1725trr
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1725t⟩
theorem c1725tll_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tll.values = true := by
  decide +kernel
theorem c1725tlr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tlr.values = true := by
  decide +kernel
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1725tll c1725tlr (by decide +kernel) c1725tll_closed c1725tlr_closed
theorem c1725trl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725trl.values = true := by
  decide +kernel
theorem c1725trr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725trr.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1725trl c1725trr (by decide +kernel) c1725trl_closed c1725trr_closed
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 17484165587
noncomputable def c1726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff00fc00000c0c3030fc
noncomputable def c1726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200c8c3233c8f31c0c4331ccc7f31
noncomputable def c1726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1726tll c1726tlr
noncomputable def c1726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380ceffc800ec03b0ce
noncomputable def c1726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3ff383f3cfcfff3
noncomputable def c1726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1726trl c1726trr
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726tll_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tll.values = true := by
  decide +kernel
theorem c1726tlr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tlr.values = true := by
  decide +kernel
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1726tll c1726tlr (by decide +kernel) c1726tll_closed c1726tlr_closed
theorem c1726trl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726trl.values = true := by
  decide +kernel
theorem c1726trr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726trr.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1726trl c1726trr (by decide +kernel) c1726trl_closed c1726trr_closed
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 18764165587
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00000c0c300cfc
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc8c32f0c8cf23cc7f31c0c4331ccc4032
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0cc3cecf38fcec338cce003b00e033bcce
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffcfccff3ffcfcff
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 21324165587
noncomputable def c1728tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd5d803adf521a600eb7d44dd803adf5000480eb7d4025803adf52f7600eb7d4bb20001e50009600079404b20001e500000000b794000000004000002df91000000fcade534c80007940
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ec8000081ed3200002078002800058a4b200000e099080000382000ab7e562af7600f2ac1d5d803cab0409600f2ac10000fc88a0400480f2ab14dd803cab061a600f2ac1
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1728tll c1728tlr
noncomputable def c1728trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12fcad8f809a80075ca86ae03ad8faf7b80eb63ed5ee03ad8f990d00eb63e026e03ad8f80962df982e0012002d8fb576000782e4dd8001e0baf76000782e8698001e0b937b80eb63e
noncomputable def c1728trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21ab9d6fbb3643475beecef7b9d6fbb3026e75beecd37b9d6fbb3d5ee75beecc000656f483000075bf29d2c81d6fd66bb2a001d72b4ca80075ca000005bd20c0049d6fbb3
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291308791242) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40265320494) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb7e4eb7bf2b01d6002c0038000), (unpackWindows 16 3 5 0x64350d5f57bdef74dee04df4c85d904b210d335765eec4dd804b00048000), c1728t⟩
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  decide +kernel
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291308791242) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40265320494) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 22604165587
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xba600eb7d4001203adf52f7600eb7d4d5d803adf52ec8000794000000000400000000b7940258001e5034c80007940
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ec8000081e4b200000e099080000382000a000162b57600f2ac10000b7e4a0400480f2ab1bdd803cab04ba600f2ac1
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1729tll c1729tlr
noncomputable def c1729trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d00eb63ebdee03ad8fb57b80eb63e2eae03ad8f8ba6000782e025800020baf76000782ed5d8001e0b8004800b63e
noncomputable def c1729trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d1d6fbb3bdee75beecf57b9d6fbb32eae75beecc000016f483bb2a001d72b4ca80075ca000a75bf5980001d6fca7
noncomputable def c1729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473308106) c1729trl c1729trr
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3627099883550) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6002c0038000), (unpackWindows 13 3 5 0xba2eafabdef7be990bb205d335765eec025800240028000), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729trl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trl.values = true := by
  decide +kernel
theorem c1729trr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trr.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473308106) c1729trl c1729trr (by decide +kernel) c1729trl_closed c1729trr_closed
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3627099883550) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 23884165587
noncomputable def c1730tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x480eb7d44b20001e502ec80007940d320001e50000064eb794000000004000003f271000000002de500960007940
noncomputable def c1730tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25803cab0400064e2281001203caac61a600eb7d44dd803adf52f7600eb7d4d5d803adf500000002281
noncomputable def c1730tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40266282964) c1730tlll c1730tllr
noncomputable def c1730tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12c8000081e0000b7e4e08002800058a000afc9d6292c80000382bdd803cab0757600f2ac1869803cab059080000382
noncomputable def c1730tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd8001e0b8096000782e4dd8001e0bb4c82df981ed32000020792c82df981ebb20b7e6078096000082e
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3214783023134) c1730tlrl c1730tlrr
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337346435777) c1730tll c1730tlr
noncomputable def c1730trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b80eb63e8698fc9e0b8004800b63e001203ad8faf763f2782e8698001e0b80963f2782e4dd8fc9e0bb5763f2782e
noncomputable def c1730trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdef93ad8f809be4eb63e4def93ad8fa10d00eb63ebdee03ad8fb57b80eb63e86ae03ad8f8004e4eb63e
noncomputable def c1730trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338822800958) c1730trll c1730trlr
noncomputable def c1730trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5bd20f4ca80075ca642075bf5992ca80075ca86af93ad8fa10d64eb63e026a001d72aeca80075ca
noncomputable def c1730trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x843475beecf57b9d6fbb386ae75beecd37b9d6fbb3000075bf29c0049d6fbb3026e75beecef7b9d6fbb3
noncomputable def c1730trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30864515) c1730trrl c1730trrr
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3675389867582) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3673807681582) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5bf275bf27580eb0016fc9c0038000), (unpackWindows 17 3 5 0x421a86afabdef7ba6f7026ec8434c85d904b210d335765eec4dd804b00048000), c1730t⟩
theorem c1730tlll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlll.values = true := by
  decide +kernel
theorem c1730tllr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tllr.values = true := by
  decide +kernel
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40266282964) c1730tlll c1730tllr (by decide +kernel) c1730tlll_closed c1730tllr_closed
theorem c1730tlrl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlrl.values = true := by
  decide +kernel
theorem c1730tlrr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlrr.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3214783023134) c1730tlrl c1730tlrr (by decide +kernel) c1730tlrl_closed c1730tlrr_closed
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337346435777) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trll.values = true := by
  decide +kernel
theorem c1730trlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trlr.values = true := by
  decide +kernel
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338822800958) c1730trll c1730trlr (by decide +kernel) c1730trll_closed c1730trlr_closed
theorem c1730trrl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trrl.values = true := by
  decide +kernel
theorem c1730trrr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trrr.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30864515) c1730trrl c1730trrr (by decide +kernel) c1730trrl_closed c1730trrr_closed
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3675389867582) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3673807681582) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 25164165587
noncomputable def c1731tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff00fc00000c0c3030fc
noncomputable def c1731tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200c8c3233c8f31c0c4331ccc7f31
noncomputable def c1731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1731tll c1731tlr
noncomputable def c1731trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380ceffc800ec03b0ce
noncomputable def c1731trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3ff383f3cfcfff3
noncomputable def c1731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1731trl c1731trr
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1731t⟩
theorem c1731tll_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tll.values = true := by
  decide +kernel
theorem c1731tlr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tlr.values = true := by
  decide +kernel
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1731tll c1731tlr (by decide +kernel) c1731tll_closed c1731tlr_closed
theorem c1731trl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731trl.values = true := by
  decide +kernel
theorem c1731trr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731trr.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1731trl c1731trr (by decide +kernel) c1731trl_closed c1731trr_closed
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 3407365587
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3f3383f33fcf03130cb0fc00000fc00c4cce
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 4687365587
noncomputable def c1733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff2fcc40320cc73313cc4c32
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1733tll c1733tlr
noncomputable def c1733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfceff38033f3383ce033b0ce333b3ce
noncomputable def c1733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc03c0cf3fcfff3003f0cf
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1733t⟩
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tll.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tlr.values = true := by
  decide +kernel
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733trl.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733trr.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 9807365587
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c310cc4f310ff0ffc00000fc33f0031
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3338fcef3c8ff2ffc83f3
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 11087365587
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f33383f300c400003f0c32
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 22607365587
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cf1f3c403100000fcc3f3031
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3333bccec0cf3f3
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 23887365587
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f33338fcec0fcc3233c83fc00000fc00c4ff2
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 5989765587
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fb03130cb0fc0003c3c03f0031
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cff300cc3f3cfcfff3
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 12389765587
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf33f80330fcc03130cbf3c0003c3c03f0f32
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 14949765587
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfe0fcc0310003c3c03f0c32
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 18789765587
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803130c8cfc0003c3c03f3cfc
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 21349765587
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe30c8cfe0fcc3fcfff00fc0003c3cf3f0031
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 23909765587
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffc03f0cfc00003c0f0f3cfc
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33f83fe33c83f23fc8ffe
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 25189765587
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f333f8ffe33ffffc00c40fc0003c3cf3f0c32
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 872981587
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333fbcfecfcf031f0370fc00000fc00c4c32
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 872997587
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcfcfec0cf3f330cb031f0370fc00000fc00c4cfe
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 873021587
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f034c3233f800d00000fc00c4c0d
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 873053587
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0f4c3233f80310003c0003f0c3d
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 873101587
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330c8ffdfff4cfef3f7c3d33f403100000fc0fc43fd
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 873109587
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330c8cfe00c400003f3c3d
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 8556165587
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c8f32fcc8c32fff0031f0cbcfc03f0cfc3cf00000c0033cfcf0ffc
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0fcc0cff33fffef3f8ffefcf8c3ef0f8f3e33f80f3
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 11116165587
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f320cc8f3230c80310cc7c323ff3cfc0ff00fc00000c033f3ffc
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffffbcfe3ff83f3fcf833e3cfbff2f3c8ff2f0f8cfe
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 21356165587
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130c8ffcfff003133f3cfc00003c003f03fc
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3ff33fbcfe33c8ff2f0f8ffe
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 23916165587
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c80310cc4c3233f3cfc00003c003f03fc
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fe3fcbc3e33f8ffe
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 3439365587
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3f03f3f3f3f83f33fcf03130cb0fc00000fc00c4cfe
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 8559365587
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf33f83f3f03c03130c8c3c000030003f0f32
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 11119365587
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00000c003f03fc
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf32f0c83323cc8cf2
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfffef0cff3333fbcfe0cf8f3efcf8ffe
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fc0f0fccff3ffcff0f
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 21359365587
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff00310cc4cfc00003c003f03fc
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f33fc8cfe3ffbc3f
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 23919365587
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f33f83f300c400003f0c32
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 3458573587
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf031c0370fc00000fc00c4c32
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 3458581587
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf031c0370fc00000fc00c4c32
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 3458597587
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3f0cc3f33fcc033c034c3200c400003f30fcc0c4c33
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 3458613587
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc034c320fcc0310000c0003f000d
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 3458621587
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0cc4f31c034ffc00c4cfc00000fc0ff0c31
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3fff20fccccf33cbcf2cf34c32f0c8ff2
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 3458629587
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30c83f300c400003f300d
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 3458637587
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cfc330fcf00d00000fc00c4c32
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 3458653587
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfccc320fccff300f4031c0c40fc0000c00c3f303d
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 3458661587
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f40fd30c7c31c0f7cfc00c70fc00000fc33f3031
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3cff3ffcc3f330cbc32cfccccf
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 3458669587
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf031c0f70fc00000fc00c4c32
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 3458677587
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcfc330fccff330cb031c0f70fc00000fc00c4c33
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 3458693587
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f000fc00000c033003fc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fc83f3333cf32c3f73fd30c8cf2
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 3458709587
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cff230c8cf20fcf03dc3f43fc00000fc00c73fd
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 3458717587
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cff30fcf3f3ffcccf3c0f4c3200c400003f30fcc0c7cf3
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 4741765587
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf03130cb0fc00000fc00c700e
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 4744965587
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf03130cb0fc00000fc00c700e
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 4748165587
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff00fc00000c0c3030fc
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c803230c8f31c0c4331ccc7f31
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3383cecf3b00e3fcbff200380ce
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 4751365587
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3f0cc3f33fcc03330cb00e00c400003f30fcc0c4c33
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 4760965587
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf20cc4f3130c8ffc00c4cfc00000fc0ff0c31
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3f3ce0fccccf033b0ce3fcbff2c0383ce
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 4764165587
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0383f300c400003f0c32
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 4767365587
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cfc330fccc3200000fc00c700e
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 4780165587
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf03130cb0fc00000fc00c703e
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 4783365587
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcfc330fccff3c0fb03130cb0fc00000fc00c4c33
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 4796165587
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0fccc3233c83fc00000fc00c4ff2
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 11144965587
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c403100000fcc3f3031
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cff3333c3f30c3b30e3c3b3f3
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 11167365587
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3bc0e0c3800e33c8ff23038c320cc40320ff000003000fc00c4f32
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f303fc0f333fff3f3cc3f33ccc03330cfc33fccc00f
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 14978565587
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30c83f303f0000f0f0031
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 16258573587
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d333403130c7c3103f0cfc0003000c0f3cfc
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcffff3cc3f330cbc3233cfc3f
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 16258581587
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcff30fcf3f3ffcf031f0370fc00000fc00c4c32
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 16258597587
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0cc3f33fcf033f034c3200c400003f30fcc0c4c33
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 16258613587
noncomputable def c1790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff0fffc003f0f0fc3f3f03c3c0ccf0303c00000003c030f03f3c
noncomputable def c1790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30d0fc343c0d3f034330d3fcc4300d3c0c4fc313ccc4f00d
noncomputable def c1790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1790tll c1790tlr
noncomputable def c1790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cbfcf2ff0cbf332ffcc83032fc0c8f3cd3c334fccd3ff343c32
noncomputable def c1790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc30ff033fc3cff0c0fc3c3ffffc800f300fcc00ff
noncomputable def c1790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1790trl c1790trr
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1790t⟩
theorem c1790tll_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tll.values = true := by
  decide +kernel
theorem c1790tlr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tlr.values = true := by
  decide +kernel
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1790tll c1790tlr (by decide +kernel) c1790tll_closed c1790tlr_closed
theorem c1790trl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trl.values = true := by
  decide +kernel
theorem c1790trr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trr.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1790trl c1790trr (by decide +kernel) c1790trl_closed c1790trr_closed
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 16258621587
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff034c320fcc00d00000fc00c4c0d
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 16258653587
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f4c320fcc0310003c0003f0c3d
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 16258661587
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc3f330cbc3233fccfdf0c7c3df3f000003f0cfc00c7cfd
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 16258677587
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcfc3d00000fc00c4c32
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 16258693587
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc323ff7ffd0fcccfd00c7c3d0ff000003f0cfc3ff3cfd
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 16258717587
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30c83f300c400003f3c3d
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 17544965587
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcff30fcf3f3ffcf03130cb0fc00000fc00c7c0e
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 17564165587
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803230c8f320ff003100000c003f0331
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffce0fcccff3c3bf0e0038c0ef03bcce
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 17596165587
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83fc00003c003f0031
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 22658581587
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f34c320fcc00d00000fc00c40cd
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 22658661587
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff4f0fdfc0f430fdfc3f40031fc0c4f0fc0000000fcfc3f0f03d
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff00fcc30ff0cffffffd0c0c83ffdfcff40ffd3fff7f032
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 23967365587
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8cce3cc80f233c80310cc40fc00003c00ff0c32
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3f0fccf33f383330fcc33f
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 23980165587
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f20cc4c32f0cbcfc0ff00fc00003c033f0031
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f333fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 1093773587
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f333383cd30c8fce00c43fccff00fc000303cc3f03f1
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 1093781587
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcccce0f34c323f3800d00c43f1c3f0000c0f00fccff00cd
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 1093789587
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff33fc00c40fc000003cc0f30fc
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc3ce30c80ce3338fce
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 1093813587
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70fccff333c0000300c0f00fc
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcccce0f34c323cc8fce
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 1093821587
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff00310cc70fc000303c03f03fc
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcccce30c8cf23fc8fce
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 1093829587
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc43fccff0031ccf00fc00000c0c0f30fc
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce33cc3f333c8ff230c83323cc8cce
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 1093869587
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33f38c323338cf30fc73fc00c40fc000303cc3f03fd
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 1093893587
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff33fc00c40fc00003c0c0f30fc
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f38cf30fccff20ff4c3233c8cce
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 1093901587
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33f38c323338cf30fc73fc00c40fc000303cc3f03fd
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 1093909587
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73fc00c433103f30fc00003c0c0f03fc
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f38cf30fccff230c8cf20fc8cce
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 1093917587
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33f38c323338cf30fc73fc00c40fc000303cc3f03fd
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 1096973587
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0370cd3fc43f1cfc7ff100c43fccff00fc000003cc3f3031
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f3c3cf3f33f38ccef33bfcdcf34fcd30cbfce
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 1096981587
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d3fc7ff1c0370310fc70fc00000fc00c73f1
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3ff383f3cfccccef33bfcdcf34fcd30c8fce
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 1096989587
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc7003103fc700fc0000000fc000c70ff1
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f3fcf3803f3c0fcc33ceccf38303230337c0cdc0038f3ce
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 1097013587
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f38c32c3373cd3ccb00d0fc400d03f00003000f0000c730d
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 1097029587
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fccf32cf34c32333b00dcc3403100000fc0fc70cd
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 1097037587
noncomputable def c1820tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc4ccf130fc4c0f130cc4cf31033c4c03133ff00031333f00000003f0c0fc30ff0cc31
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c32cc0c83c3233f34c3cd03f3430320333400cd30334c30d30034cc0d33c34cccd
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1820tll c1820tlr
noncomputable def c1820trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3833ceccf3b30ce0fc3b3f0ecf338330ecc03b3c0eccfcb3f32cc3cb3cf2cffcb330e
noncomputable def c1820trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3ccfcc3ff300fcc3f33cfccc33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1820t⟩
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tll.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlr.values = true := by
  decide +kernel
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trl.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trr.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 1097069587
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd3fc7ff1c0f70310fc70fc00000fc00c73f1
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3ff383f3cfccccef338c323ff7ffd3038fce
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 1097093587
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40310cc43f13f000fc00000c033003fc
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccff23338fce30c8f32ccf70fdcff4cf2
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 1097101587
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4ff10fc73f1ffc703133c70fc00000fc00c7cf1
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcfc0e333bffdcff4ffd30cbcce
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 1097109587
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f33fc8c3233c8ccec3f43f1c0f43fc00000fc00c73fd
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 1097117587
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33f38c323338cf30ff703dc3f403100000fc0fc73fd
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 1100173587
noncomputable def c1826tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc00ff303fc30ff000fc0000000c0c030300fc
noncomputable def c1826tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc40331c0cc40031c3ff0cffcf3ff30031
noncomputable def c1826tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1826tlll c1826tllr
noncomputable def c1826tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc73ff13ffc7cff103fc70ff133fc43ff1
noncomputable def c1826tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8ffcdfff343fcdc3f34cfcdf3f373fcd
noncomputable def c1826tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1826tlrl c1826tlrr
noncomputable def c1826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1826tll c1826tlr
noncomputable def c1826trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cec0338c0cef033b000e0c3cb30f20003800ce
noncomputable def c1826trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3bf3ce03f3b33ce30f3bc3ce0cf38f3ce
noncomputable def c1826trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c1826trll c1826trlr
noncomputable def c1826trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fccffcef3f383fcecff3bffce
noncomputable def c1826trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1826trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1826trrl c1826trrr
noncomputable def c1826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1826trl c1826trr
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1826t⟩
theorem c1826tlll_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tlll.values = true := by
  decide +kernel
theorem c1826tllr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tllr.values = true := by
  decide +kernel
theorem c1826tll_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1826tlll c1826tllr (by decide +kernel) c1826tlll_closed c1826tllr_closed
theorem c1826tlrl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tlrl.values = true := by
  decide +kernel
theorem c1826tlrr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tlrr.values = true := by
  decide +kernel
theorem c1826tlr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1826tlrl c1826tlrr (by decide +kernel) c1826tlrl_closed c1826tlrr_closed
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1826tll c1826tlr (by decide +kernel) c1826tll_closed c1826tlr_closed
theorem c1826trll_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trll.values = true := by
  decide +kernel
theorem c1826trlr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trlr.values = true := by
  decide +kernel
theorem c1826trl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c1826trll c1826trlr (by decide +kernel) c1826trll_closed c1826trlr_closed
theorem c1826trrl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trrl.values = true := by
  decide +kernel
theorem c1826trrr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trrr.values = true := by
  decide +kernel
theorem c1826trr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1826trrl c1826trrr (by decide +kernel) c1826trrl_closed c1826trrr_closed
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1826trl c1826trr (by decide +kernel) c1826trl_closed c1826trr_closed
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
