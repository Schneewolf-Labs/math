import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c949M : Machine 4 := unpackMachine4 10536313217
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff40fd03070c1c3f4ff0ffc0cf000c0c30f3c0c01
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33c03e0f0f332c0c83323ccb3c3
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 15656313217
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0f03200fb3c303f70c130f4c0100c0c3003070fd
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 16936313217
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c3030040c1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffc303ff3c300f8c3e0f0cfc3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 20776313217
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd3f043c1cf04c3d0304ff030043f000c0c30cfc30c1
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3f0c3c3cf0c0ff0ff80fec3fb032cff4ffd00fb3fe
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 22056313217
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3d03070c100c0c3030043c1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcf0cfc303ff0fec0c803e03f83c3
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 424313277
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c3303001cc0070f0c000c3303003c30cf0c
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0cc03e0cf0f03f2303f4c03200fc8003e
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 424313397
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41832012248000de75345be6f9b0011200008040000003201000837b20900024dec8240000000060124380001800000c830601345806f9b0
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112f9bd94c89a4dec5c2011201bd84c0003d9061300080001238002320c48e226937cdeb4044bd90a3122480000e0889a0dec5c2
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591109502893) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26f98df37b20f9bc037b20c9bd837b00018000), (unpackWindows 5 3 5 0x1134011244900020000), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591109502893) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 424313477
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00100304f0fcfc3f030010fcf0ff3c000c3303003cf3ff3c
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c3fcf0c003efc0f833c30cfc8f3f2f03f4c032f00cbf3f2
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 424313497
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3303f4c032000f83001000c3303003cf000c1
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 488313277
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab9200008040000003201012a38b1d32aea8e2c74c01120000806aeaaa2a744012ac9a9d12aea8003744000000006012438000180012aa8a9d12aeab26a744
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x255cc9aa355d57326a8d5255ca8aa355d572a2a8d50008c9aa3549570e2c9a5755c38b2695c92000389d0000c9b0804892000389d000838b26940022a2a8d5
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44220929) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755c01c6ac80024551ab2255d164eaa9d574593aaa255c01c6ac9d574551aaa255d3546aa9d57000048e72480000e08002000048e255d1546aa9d574d51aaa
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12b164d4eeaeac59353babab15454ec04acd5153babab35454ec0004d516130001164d84eae480716130009164eac804480716130001154584c04ac55153b
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 617945778) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588947391362) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45939aa315440388e2c64d4a8a80018000), (unpackWindows 10 3 5 0x2aea8095755c4abaae48089724844900020000), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44220929) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 617945778) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588947391362) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 488313337
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc030c00c0c0333ff0cf3c333f0000333f30cf0c33330030c000300c0c330300f0c330f0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf303ccccf33030cc0fc333f0ccc3300f0c0cc33330c00c30cc0c0f0333c0c30c30cf0c
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c8c3fd33ff4c0fd03cf400fd333f43f010cc040f010f0043fcccff30300100c0400c1
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c03c30cf0c0c3e33fc8003e0330cc3f2333c803f2303c8c33233cc800f2033c80ff2
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 488313357
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf030330ccc0333ff00c0303c0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1000f433010f00403010fc0733cccff3330cc0fc333f0ccf3303001
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc8cf32300c8c3fd33ff4cc32303f40f3d33cf4033d030f4cc3d30cf4ccfd
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c0cc30030c30c30f30ccff2000f8ccf2303c80cf230fc80c3e
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 488313377
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x892000389d5248000e2740000003201011200008066a480002010000cab08066ab8e2c754012ecab1d526ab8003744000000006012438000180012e38b1d526abb2ac754
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22480000e0949200003820008cab2b3493532acacd54d4cab2b366a98e2c5390126cab14e66a9800353924d438b2a955350e2caa5012638b14e66a9b2ac539
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551733925) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d401ba778002458e9de24d55656ec95355595bb224d401ba7789354595bb254d51656ec95350071bb254d400012389350071bb200091656ec80025595bb2
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12756558ae6a9d59562b0001565584c049c59562b9aa716558ac04480716139a9201c584c935558e9de54d5163a778002558e9de54d5563a7780004595613
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 632775305694) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156562ca8071655838b00018000), (unpackWindows 10 3 5 0x26a9809354d449aa6a48089524844900020000), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551733925) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 632775305694) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 488313557
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf400fd03c04300100c0400c10cff030fc0f3f0303c000c330300fcf03ffc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c303f0c0cc303fc8003e00f0c00f2033c80ffd033f403fd300c803f2
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 3112313217
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd3f0403d30f70fd
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe0cfb33ec3f803e0ccb3323ccb03e
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3c30c3c3cf0c0cf
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 4392313217
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff70fd3f04c3d03f4cfd
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803e0ccb3323ccb03e
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 5672313217
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320ff73fd3ff70fd3f04c3d03f4cfd
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c965tll c965tlr
noncomputable def c965trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe0cfb33ec3f803e0ccb3323ccb03e
noncomputable def c965trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3c00f0f0f3c33f0c0cf
noncomputable def c965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c965trl c965trr
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965trl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965trl.values = true := by
  decide +kernel
theorem c965trr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965trr.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c965trl c965trr (by decide +kernel) c965trl_closed c965trr_closed
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 8232313217
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043ff00c0043f30000c330300ccc033f0
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3f730fd033f73f3d0ff07303dcccf4c0fd
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f80f3e303f80f3203ff73ffd300c8003e
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3c0fc333ff803c30cf0cc0cf
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 10792313217
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff03007cf000c0c3033c0ff0
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff4cfd0ff40fd3304fc130f70fd
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cf8f32c0c8332ccc803e
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 15912313217
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff03007cf000c0c3033c0ff0
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff4cfd0ff40fd3304fc130f70fd
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cf8f32c0c8332ccc803e
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc3cff83c3cf0c0ff
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 17192313217
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc13f070c1f0040c13304ff0ffc0cf000c0c30f3c0c01
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccbffdcff4ffdc0c8cfdf3f40fd30f7c3dc3f43fd
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfecffb0fe3cfbf3e33fbc3e0cfb03efcc803e30fb33e
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffffc303ff3c3fff83c33f0f0ff
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 18472313217
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc13f070c1f0040c13304ff0ffc0cf000c0c30f3c0c01
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32fff70320cc83fdcff70fd30f40fd33f4ffd
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c3c3fcfb0fecff833eccf8c3e00fb03ef0f8f3e
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3f0ffc3f0fccff
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 21032313217
noncomputable def c971tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff0ffc0c01f3c03f000c0c3033c33f0
noncomputable def c971tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f70fd33f4fc133043c1cf04c3d
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c971tll c971tlr
noncomputable def c971trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33eccc8f323ff70320cc803e
noncomputable def c971trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c30ffb3fe0f0cfc3
noncomputable def c971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c971trl c971trr
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c971t⟩
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tll.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tlr.values = true := by
  decide +kernel
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971trl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971trl.values = true := by
  decide +kernel
theorem c971trr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971trr.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c971trl c971trr (by decide +kernel) c971trl_closed c971trr_closed
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 22312313217
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f4cfd0ff4c3d0f073c13f040fd
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccf8f32c0c8332ccc803e
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c30ffb3fe0f0cfc3
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 24872313217
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff03007cf000c0c3033c0ff0
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff4cfd0ff40fd3304fc130f70fd
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cf8f32c0c8332ccc803e
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc3cff83c3cf0c0ff
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 3176313217
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000068e25b0000e75ad8b00008ad012c01d70e48d200003820000000c806d89800058d00000000601a438000180011a00008048d20003a9d
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12c08e9d8c96c000bb4f00091d3b56c96c0011d5b011a01d5c4c00069da7130000e42100c00069c84030000ed3900c0020eaeb37
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34636803) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x8eb4ed007500231d39da769c8721084200018000), (unpackWindows 6 3 5 0x96c0096011a46900020000), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34636803) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 9576313217
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1958d637400045d261122c8000e2740060e358dd032f1ac6ae00458000201000000006016438000180032e01c6ae00000003201
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11ac5ccc000562e403011601c5c4c0020e2e92f0000842100c0003908403000800016380060e2ebca001958baf2800045c8403
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597537325954) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x158d471ac6b100e358b871745c8721084200018000), (unpackWindows 5 3 5 0xc011645900020000), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597537325954) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 10856313217
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x838ba4bc0003ab1403011601c5c4c000450840300011749a480002108403000158a100c8b2000038222c8000e27400045d58b5011600008040000000180590e00006000068e2eac80000000c804002000058e
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45d5756201c471756288a1084200018000), (unpackWindows 4 3 5 0x11645900020000), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 14696313217
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x837b22bc045806f6130000f9d584c00055884030000842100c000310840300013ab100c8b2000038222c8000de740020df3ac5011600008040000000180590e0000600048806f9b00000000c804002000058e
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e751be601be7565588621084200018000), (unpackWindows 4 3 5 0x11645900020000), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 15976313217
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f303fcc0fe300c8003e0cf0c33c1cc0f43001000c3303000304c0fd
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 21096313217
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f43cfd0fcf40fc10c0f4c0fd003040ff00c0040cf0000c3303000fc003c1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc00ff0cf0c0f3f033fc0cfe00ff8003e0fff4c032003f80ffe
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 22376313217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff0cf0c0f3f03cf8c032000f8c0fecc0f40cc10cf043001000c3303000304c0fd
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 744313237
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc03ec3f70320fcf0c130040c1333003030c300cf3300fd
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 744313257
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c0103070c13333ccc00c0c30f033001
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cf3c3f4032c0cbcf3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 744313277
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03ec0c803e0fcc0fd03070c1f33003030c0ccc30070fd
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 744313337
noncomputable def c984tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30033300cccfc330f0cf3c33ff0cccc03c30cf0c33030000c03030030c33f30
noncomputable def c984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cc0f33030cc0fc333f0ccc330330cccc30030c330333c0c30c30cf0c
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c984tll c984tlr
noncomputable def c984trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f4c3fd003f43f0100304c0fd0f004ffcc0c004f3cc3f33333cccff303301
noncomputable def c984trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30ffcc0c3e33fc8003e00fccc0f2333c8c332300c8cc3233cc8c3f2
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c984t⟩
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tll.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlr.values = true := by
  decide +kernel
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trl.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trr.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 744313377
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c13307cc1f330c0100c0c3033300c1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3ccf8f3e00fb03e0cfbf3e
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 744313477
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307cfc00c0c3033f0c01
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3ec3f703200f83f3
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 4648313217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfd03070c100c0c303004c3d
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cfcfccff303fb0fe0fcc0cf
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 5928313217
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 11048313217
noncomputable def c989tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c989tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3f04c3d03f4cfd
noncomputable def c989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c989tll c989tlr
noncomputable def c989trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f833eccf8f32c0c8332ccc803e
noncomputable def c989trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3c0cf0fcf3f33fcf0cf
noncomputable def c989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c989trl c989trr
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c989t⟩
theorem c989tll_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tll.values = true := by
  decide +kernel
theorem c989tlr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tlr.values = true := by
  decide +kernel
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c989tll c989tlr (by decide +kernel) c989tll_closed c989tlr_closed
theorem c989trl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989trl.values = true := by
  decide +kernel
theorem c989trr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989trr.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c989trl c989trr (by decide +kernel) c989trl_closed c989trr_closed
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 17448313217
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200f8cfd03f70fdf3f40c1c304c0100c0c30f007c3d
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f333fbcfecfcccff
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 18728313217
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec3f4cfdf3f40c1c304c0100c0c30f0040fd
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 22568313217
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f4c3d03f4cfdcf070c10f04c0100c0c300304fc1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ff03ff3f33fcf0ffcffb0fe0ff803efff703203f83f3
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 3432313217
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0cb03df0f40fdf0040c100c0c3030070c1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f33fcfff333cfcf3f0f8cfef3f83f3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 4712313217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f40fdc3f40c100c0c3030070c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f3c0f8cfef3fb3f3
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 5992313217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfe30c803ef3f70fd33f7032f0f40c1c307c3000c0c3030040fd
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03fff3003f3f300cc3f33fcc0cf
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 11112313217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ef0f40fdc3f70c13304c0100c0c300307cc1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcfccff3ffcccfef3f8f3e0cfb33efcf83f3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 16232313217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f40fdc3f40c100c0c3030070c1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f333fbcfe0fccff3
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 17512313217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d03f70fdf0040c100c0c3030070c1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3f0f8cfef3fb3f3
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 18792313217
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c803ef3f70fd33f7032f0f40c1c307c3000c0c3030040fd
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcff3ffcc3f3f3fbc33cfcfc3f
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 22632313217
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c100c0c3030043c1
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccffefff83f3f3f83fe03fb0fe33fb3fe
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcc0ffc3ffcff
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 25192313217
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e33fbffdc3f7cfdc0cb0c1f0f4c0100c0c3003040fd
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f33ffbffecfcccff
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 3496313217
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d03f70fd30040c100c0c30c0070c1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f300f8cf3f3ccff3
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 4776313217
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c0f83f33fcf03203f70fd030403030c0c01c30403e
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 11176313217
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303200fbcc103f70fd03070c100c0c303004cc1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cff3ffccccffcf83f30cfb33e3cfb3f3
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 16296313217
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f300f83f33fcf0fdf0f40fd030403030c0c01c307032
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 17576313217
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c3030040c1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f300fbc3e0fccff3
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 22696313217
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cb3fd3ff4cfd03f70fd0ff4fc10f073c1030403030c0c01c304c3d
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ff3fcc3f3cfcc3fe03fb0fecff80ff
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1064313237
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf833f300304c0fd300c803cc03f30000c000c33030003303001
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 3688313217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fd33f43fd03f403d30f70fdcf070c10f04c0100c0c300304fc1
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf3fcc3f3cfcc0cf03cc3fecff80fec0c803ec3fb0f3
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 4968313217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdc3f4c3d03f4cfdcf070c10f04c0100c0c300304fc1
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfcfccff3c33c3fecff80fec0c803ec3f83f3
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 6248313217
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fdc3f4c3d03f4cfdcf070c10f04c0100c0c300304fc1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033cff3003f0cf0fcf3fe00cf0fe00f80fe0ffb3f3
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 8808313217
noncomputable def c1012tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc1033043cc10c30730010030730c1cfcc00f300fcc03330000c33030cccc03001
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f73cfd033f430fdcc3f4ccfdcfcf7303dcccf43fc1ccf040fc1cff04c0fd
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1012tll c1012tlr
noncomputable def c1012trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fe303f8ccfe03cf8033e30cf8cf3e000fb3ffd300c8cffdccff40ffd0fff4c03e
noncomputable def c1012trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3cc0cf3333cc3cf0ffcf33f303fcc03f303ff8cffe0cfcf3ff3
noncomputable def c1012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1012trl c1012trr
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1012t⟩
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tll.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlr.values = true := by
  decide +kernel
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012trl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trl.values = true := by
  decide +kernel
theorem c1012trr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012trr.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1012trl c1012trr (by decide +kernel) c1012trl_closed c1012trr_closed
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 11368313217
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff03007cf000c0c3033c0ff0
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f803e03fb3323ff70320cc8f32
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff3cff83f3cfcc0cf
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 12648313217
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc103f043fc10cf043cc1cf30733c1cc30400c10c3043001000c33030cc0040cc1
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff43ffdccff73cfd0cff40ffd333f730fd033f4c0fdcccf73f3d0c3f43cfd
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333333ff8333330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3cc0cf3333cc3cf0ffcf33f303fcc03f30fccf3f330cfcf3ff3
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 16488313217
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdc3f4c3d03f4cfdcf070c10f04c0100c0c300304fc1
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3fc3fecff80fec0c803ec3f83f3
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 17768313217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc1f0040c100c0c3030070c1
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 19048313217
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030070c1
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf3fe03fb0fe0ffbc33
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 21608313217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd3f043c1cf04c3d0304ff030043f000c0c30cfc30c1
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcc3f3cfcc0ff0ff80fec3fb032cff4ffd00fb3fe
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 22888313217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdc3f4c3d03f4cfdcf070c10f04c0100c0c300304fc1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3fc3fecff80fec0c803ec3f83f3
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 25448313217
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdc3f4c3d03f4cfdcf070c10f04c0100c0c300304fc1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3fc3fecff80fec0c803ec3f83f3
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 5032313217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff4c0fd0c3f400c1000c330300c004303d
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c0ffe000f800fe00ff833f3
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 16552313217
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303ffcc032000f80ffe00304c0fd000c330300c00433fd
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 17832313217
noncomputable def c1023tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdfc0f4c0fdf03f7f001000c330300c00400c1
noncomputable def c1023tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe000fbf03e3c3f8c0320cff4f3fdfcff7c032
noncomputable def c1023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1023tll c1023tlr
noncomputable def c1023trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3ffff833f33cfcc3ffe3cffbf3fe03ff8fffe
noncomputable def c1023trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fffc3fc33ff3cffc0fff
noncomputable def c1023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1023trl c1023trr
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1023t⟩
theorem c1023tll_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tll.values = true := by
  decide +kernel
theorem c1023tlr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tlr.values = true := by
  decide +kernel
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1023tll c1023tlr (by decide +kernel) c1023tll_closed c1023tlr_closed
theorem c1023trl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023trl.values = true := by
  decide +kernel
theorem c1023trr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023trr.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1023trl c1023trr (by decide +kernel) c1023trl_closed c1023trr_closed
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 19112313217
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e303f433fd300c800c1000c330300c007f03d
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3c3fff0ff0cffc33f3fc3f80ffefc0cff03f
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 21672313217
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f40fc1303f43001000c3303003fc000c1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc33f300ffc03fe0fff4c032000f80ffe
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22952313217
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc33f300ffc03fe300c8003e03ff833fd303f430fd003040030cc0c0300103f043ffd
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 5096313217
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fdc3f4cfd03070c100c0c303004c3d
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fcf3f300f80fe0ff8ff3
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 8936313217
noncomputable def c1028tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30730c10c0073001003040f300fcc03330000c33030cccc33f30
noncomputable def c1028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdcc3f7303dcccf73f3dccf043fc10f3073cc10cf073fc1
noncomputable def c1028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1028tll c1028tlr
noncomputable def c1028trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf8c0fe00cf8c33e03cf8c032000fb33fd333f73cfdcfff4c03e
noncomputable def c1028trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf3333cc3cf0cfcf33f330ff8cffe00fcc0ff3
noncomputable def c1028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1028trl c1028trr
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1028t⟩
theorem c1028tll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tll.values = true := by
  decide +kernel
theorem c1028tlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlr.values = true := by
  decide +kernel
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1028tll c1028tlr (by decide +kernel) c1028tll_closed c1028tlr_closed
theorem c1028trl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trl.values = true := by
  decide +kernel
theorem c1028trr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trr.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1028trl c1028trr (by decide +kernel) c1028trl_closed c1028trr_closed
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 11496313217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4ff0ffc0cf000c0c30f3c0c01
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff3ccc8f323ff70320cc803e
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 17896313217
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3efff70fdf3f7032f0f40c1c304c0100c0c30f0040fd
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfffef3f8ffe0fcfff3
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 21736313217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd3f043c1cf04c3d0304ff030043f000c0c30cfc30c1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcc3f3cfcc0ff0ff80fec3fb032cff4ffd00fb3fe
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 23016313217
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd3ff40fd3f04c3dc3f70c10f04c0100c0c3003073c1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3fcc0ffc3ff3fe0fcf0fe00f80fe0ffb3f3
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 424641297
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300c03e3307032c0f8c01030400c00c3030c0330c1
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
