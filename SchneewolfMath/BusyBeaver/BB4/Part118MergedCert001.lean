import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1034M : Machine 4 := unpackMachine4 424689337
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30730c10c0073001003043330cccc33030000c0303000cc0c00c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfb3003000f8c03e00cf80ccd3333400cd0f3073cc130334c032
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 424769337
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303333ff0300300ff00cfc333f00ffc33f3003cc03f300ccc000300c0c33030cccc003f0
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc10cf0733c10f30730c1033073cc1003043001cc0040fcc00f30c3cc33f3030c1
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff733fd03ff73cfd333f43cfd0cff730fd303f430fdcfcf73fc1cc0f7333d003f40cfd
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300303ff8cffe00ff8c0fe333f8c3fe03cf8033e30cf8003ecfff4c032300f8cf3e
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 424777337
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1003300c00c303030c0c01
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e03fb0fec3f70323f04c3d03f403e
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 424641357
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c03c304032c0cb001300700c00c000c00040c1
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 424641397
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c003e0000c30030c00400c1000c0000c30030c032
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 424689437
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1cc3043001cc00400c10ccc33330000c3303000cc0c03c
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ecc00c003e300f8033e03334cccd0f3073cc130334c032
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 424705437
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc003cc0f3cf000c0c3033c0ff0
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3f04c0d03370c13cf0c010304cc1
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303eccc8f3200fb0320f373cd3f34332
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0cc03ccfb0fecff8cc3
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 424769437
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3ff000f303c0fc33f000c0c30f0c0ff0
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ffcfff0c01f3f03fc03f30fc33f33fc
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfdff04c3d0f073c13f040fd
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecff803e3ff7ffdc0c80fe
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 424777437
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0703c00c0c3000f0c01
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fb03230f40fdc3f403e
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 424649537
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c303003c0cf0
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c0103043fcc0f00fcc3f33fc
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1043tll c1043tlr
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fe00fb03ec3f8fcd0f373cd30343c1cf04fc13337032
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 424657537
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1c004c01030403cc0f30f000c00f033c0001
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8c03c0c803e03f83cdcf34c0d3f0400d0334032
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 424665537
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04c0103070c133c003c00c00f0c3c303c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f80fec3fb3cd3f04c0d0f37032
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 424689537
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300303cf8c0fe300cb300d00f34003e0330430010030430f0000c00f30300f033c1
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 424729537
noncomputable def c1047tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c3c3003c0cf0
noncomputable def c1047tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33fc3ff3cfcc0f3c3c33f03fc
noncomputable def c1047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1047tll c1047tlr
noncomputable def c1047trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3d33f73c103070c10f04fc1
noncomputable def c1047trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fe3ff703200fb0fe
noncomputable def c1047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1047trl c1047trr
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1047t⟩
theorem c1047tll_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tll.values = true := by
  decide +kernel
theorem c1047tlr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tlr.values = true := by
  decide +kernel
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1047tll c1047tlr (by decide +kernel) c1047tll_closed c1047tlr_closed
theorem c1047trl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047trl.values = true := by
  decide +kernel
theorem c1047trr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047trr.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1047trl c1047trr (by decide +kernel) c1047trl_closed c1047trr_closed
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 424737537
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c307c0103043c1c0f3cf000f30f000c00f033c0c01
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe300c03efff703203f83fdcff4cfd30f7c3df3f4ffd
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 424745537
noncomputable def c1049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1fff0c01f0043fccff0cfc03f30fcf3f0ffc
noncomputable def c1049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1049tll c1049tlr
noncomputable def c1049trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff70320ff73fd3ff7c3d33f7fc1cf04fc130f7cfd
noncomputable def c1049trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cff8ffefff8cfef3f80fe00fbc3ec3f83fe
noncomputable def c1049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1049trl c1049trr
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049tll_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tll.values = true := by
  decide +kernel
theorem c1049tlr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tlr.values = true := by
  decide +kernel
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1049tll c1049tlr (by decide +kernel) c1049tll_closed c1049tlr_closed
theorem c1049trl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049trl.values = true := by
  decide +kernel
theorem c1049trr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049trr.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1049trl c1049trr (by decide +kernel) c1049trl_closed c1049trr_closed
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 424769537
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1cff0c01c3f303c03f03fc3fc03f0cfc30f000c00f033c003c
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff4fc10f073c130f4ffd
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 424777537
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc130f43c103070c1cf0403cc0f30f000c00f033c0c01
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c0303fb0fe0ff8ffdc0c83fdc3f4cfdcff403e
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 424641557
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300ccc1c0c803e30040c100c003cc0f30c1
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1704641577
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f0c01
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8c03303fcf203cb0f233c803e
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 2984641577
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c1c30700100c003cc0f0c01
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303fcf203cb0f233c803e
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 4264641577
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0ff3cb0f233c803ec0c80c1c30703c00c003c30040f2
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 10664641577
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203070c1c0c8c0100c003cc0f3c01
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f8c03303f03e33cbcf200f8c3e
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 11944641577
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cf00f0000f30030003cc0320c3c83001000c0c03c00304003e
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 15784641577
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330ffcf2c3c8cf200fb03203070c1300403000f303cf0040f2
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 424641597
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc304c33c0c004c03c000c0033000cf33001
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30c30c3cc30c0cc300cf8c33e300c8003e300fb3003
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 488689217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc1cc00400c10c3043330cccc33030000c0303000cc03001
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfb3003000f8c03e00cf80ccd3333400cdcf304c00d30334c032
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 488713217
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0300f8032c0c800300340c1c30700100c0001300700d
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 488729537
noncomputable def c1062tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc0c3cf0f03f000c0c30f0c33f0
noncomputable def c1062tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc33f3cfc0ff0ffc
noncomputable def c1062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1062tll c1062tlr
noncomputable def c1062trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f70fd33f703dcf04fc100f4c3d
noncomputable def c1062trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fe3ff703200fb0fe
noncomputable def c1062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1062trl c1062trr
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1062t⟩
theorem c1062tll_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tll.values = true := by
  decide +kernel
theorem c1062tlr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tlr.values = true := by
  decide +kernel
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1062tll c1062tlr (by decide +kernel) c1062tll_closed c1062tlr_closed
theorem c1062trl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062trl.values = true := by
  decide +kernel
theorem c1062trr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062trr.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1062trl c1062trr (by decide +kernel) c1062trl_closed c1062trr_closed
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 488769237
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073ccc3303cc300400ccfc0ff033c003003c30f00fc00cc
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 488769257
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04c010f333cc03040cccfc0ff033c003003c30f00fc30cc
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff4c3d00f703d03f4ffd
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 488769277
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cf330cc0f30c013fc03f0cfc30f000c00f033c00cc
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 488769337
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333333ff0303300ff00cfc333f00ffc330f0cfcc030f003cc000300ccc333300fcc003f0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc1ccf040fc1cf3040cc10f30433c10c307300100304cfcc30f300fcc0c00730c1
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff733fd03ff4c3fdcf3f403fd0cff4ccfdcc3f40cfdcfcf4c03dcc0f7333d0c3f43cfd
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300303ff8cffe00ff8c0fe333f8c3fe03cf8033e30cf8003ecfff4c032300f8cf3e
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 488769377
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30010333003cc03f300ff0000c030f0033c000cc
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf4333d03cf4303d00f040fc1300f4033d
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8033203cc83ffd0f3f403fd0cff4c032
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3cc30cf0f3003033f803fe03ff830c3
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 488769397
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30010333003cc03f300ff0000c030f0033c000cc
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3d00cf4333d03cf4c03d0030403c103f04303d
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe00cc80f32000f83ffd0f3f403fd0cff4c032
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c30c3cc30cf0c030300ff80ffecc00c0f03
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 488769437
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30073fc3ff3ffc33f3cfcf0f00fcc3f03fc
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f703d30f4cfd3f07fc1c3043c1cf0403d
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fec0c803ecff4ffdfff40fe
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 488769457
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cff30fc0ff0c013fc03f0cfc30f000c00f033c00fc
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 488769477
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfc3fc3ff003f3cf00fc30f000c00f033c33f0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1fff0c010ff33fc3ff3c01
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c83fdcff4ffdf0f4cfd00f703d30f7cfd
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 488769537
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cff30fc0ff0c013fc03f0cfc30f000c00f033c00fc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 488769557
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c1cff30fc0ff0c013fc03f0cfc30f000c00f033c00fc
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03fb03200fb0fecff4cfd0ff703d3f0403d30f4ffd
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 488777217
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f03dc0c803ec304cc100c0c01030403d
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 14568785217
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb03d33f7cfd03070c100c3c30300403d
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffe300cc3f0ffb3fe33cbcf200f8ffe
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 8296657217
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03070c1330400100c303030c0c01
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c03ec334032c0cb03e
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 8296665217
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f00fb0cdc0cb03e33040c1c304c3000c303030040cd
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 8296673217
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f00fb0cdc0cb03e33040c1c304c3000c303030040cd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 8296689217
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc1cc00400c10c3043330cccc33030000c0303000cc03001
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cc00f300f8033e30cf8cccd300c8c0cdcf30400cd03334003e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 8296713217
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106c9c4c8b2000881f0001272100c00021084030000e42100c000364e40300080001638002220d92d22c80000e0804580002010000000060004581106900000000c8056438000403
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b20220d939106c9c8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 8296737217
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc130f40c1c304cc1f0c0c0100c303030c3c01
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03e300c00ff3f703203f70fd33f403e
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 8296745217
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc103f40c1c304cc1f0c0c0100c303030c3c01
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3e300c00f00fb03e33f7cfdc0c8c3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 8296777217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c303030c30c1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0fe300c00f00fb03e03f70fdc0c80fe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 8296793217
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106cdc4c8b2000881f0001372100c00021084030000e42100c000366e40300080001638002220d9ad22c80000e0804580002010000000060004581106900000000c8056438000403
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b30220d9b9106cdc8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 9576641217
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc0c803e300c0c1c30700100c00013004032
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 14696689217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c10ccc33330000c3303000cc03001
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003300fcc03e00cf8c33e33334c032cf304c0cd03334003e
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 14696705217
noncomputable def c1087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c0c3033c0ff0
noncomputable def c1087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd3f370cd3f04c0d0334ccd
noncomputable def c1087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1087tll c1087tlr
noncomputable def c1087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ccfb0fecffb03eccc8f3200f833e
noncomputable def c1087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfc03ff30cfc3ff0f03f
noncomputable def c1087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1087trl c1087trr
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1087t⟩
theorem c1087tll_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tll.values = true := by
  decide +kernel
theorem c1087tlr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tlr.values = true := by
  decide +kernel
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1087tll c1087tlr (by decide +kernel) c1087tll_closed c1087tlr_closed
theorem c1087trl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trl.values = true := by
  decide +kernel
theorem c1087trr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trr.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1087trl c1087trr (by decide +kernel) c1087trl_closed c1087trr_closed
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 14696777217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f040c100c0c3030070c1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc0fec3f703200fb0fe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 14696793217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b200003820000000c8048b20013abd00093aceb14048d6759b00000000060164780009a0012209d66c00458000201
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24eac8af011609d584c000567561322c80021e7c0005588403590e000100c00021084030000c42100c0004eac403
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x567504eb3acc009ceacab10c4210840000), (unpackWindows 4 3 5 0x11645900020000), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 21096657217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04001c0070f000c00f033c0c01
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f03fb0fe300c032c0c83cd30340cdcf3403e
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 21096665217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c133c0c0100c00f0c3c00c1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f8c0300fc03e0f373cdc0c80fe
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21096673217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34c0d33373c1c3043c13f04c01cfc0ff033c003003c30f00fc00c1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcc0300fc0ffcffb0fe0ff803e3f3703203fb003
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 21096713217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116c9c4c8b2000889f0001272100c00021084030000e42100c000364e40300080001638002222d92d22c80000e0804580002010000000060004581116900000000c8056438000403
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45b20222d939116c9c8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 21096737217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff04c3dcf070c10f04fc1f007cf030070f000c00f033c00c1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0fe00f80fe300cffdfff43fd33f7cfdcff7032
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21096777217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4fc10f073c130f4c0103070f000c00f033c30c1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0ffb3fe300c03e03f8ffd0ff73fdc0cb0fe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 21096793217
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116cdc4c8b2000889f0001372100c00021084030000e42100c000366e40300080001638002222d9ad22c80000e0804580002010000000060004581116900000000c8056438000403
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45b30222d9b9116cdc8721084200040000), (unpackWindows 4 3 5 0x11645900020000), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 22376641217
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc03ec0f8c03c304cc100c0c010307032
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 744649537
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33040c1c3073fcc3f03fc300703ccfc0ff033c0030c0c3c300fc00fc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe3f343cdcf34c0dcf04fc13337032
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 21224673217
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c03f0cfc00f000c0c30f0c30f0
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03373c103070c10f04fc1
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb0320f373cd3f3403e
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3300fc0ff
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 744689237
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c3330c300400c00c3c3003c300c
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03e03f8ccd0f073c13037032
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 744689257
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cf0c13337032cc30c0100c3c300c300c1
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 744689297
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c00c303330cccc0300c00cc30330000c330303c0c0c330
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c330700c10c30730c10c007300130c30330cccc3000c1
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300fb0ccd33334c0320c33730cd0f3073cc1303340ccd
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333ccc0f3033cf0cf3cc0cc00f3c0cf8c33e300cf00f3
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 744689357
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c01cf007300100004300103004f00c00c30000c000c0f03030030c30c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cc303330cc8003ecc0cc0032300c830cd0c037300dcc3340332
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 744689397
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33043cc10c30730010030730c130c30f33000c300330000c0f0300ccc03001
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3c33cc0cc033e30cf80c33000fb3ccd300c80ccd0c33730cd0f334c03e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 744689437
noncomputable def c1105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0cc3c00f300fcc33f3000cc03330000c330303c0c33330
noncomputable def c1105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100cf0c33ccf3c0c03c330f03001
noncomputable def c1105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1105tll c1105tlr
noncomputable def c1105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c0cd0c33730cdcc037330dcf30433c1ccf073f0d
noncomputable def c1105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfecc0cc0f3e33cf8c0fe300f8033e30f34c032000f8c33e
noncomputable def c1105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1105trl c1105trr
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1105t⟩
theorem c1105tll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tll.values = true := by
  decide +kernel
theorem c1105tlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlr.values = true := by
  decide +kernel
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1105tll c1105tlr (by decide +kernel) c1105tll_closed c1105tlr_closed
theorem c1105trl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trl.values = true := by
  decide +kernel
theorem c1105trr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trr.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1105trl c1105trr (by decide +kernel) c1105trl_closed c1105trr_closed
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 744689457
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf0323304ccd00f8c01030433c00c3c30ccf30c1
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 744689497
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13cf3f3c300433c00c3c30f0f333c
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cc03e3337ccdc0c8c33
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 744689537
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16438003c250000000c8040003ecf20101178655f008b80f0caac0116c655f00045800020122e0c632ab000055f679022c801e26700458f13790000000006008748000180000137d9e408b8618caac
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16438000483000937d96f800255f65be22e0c6556f8002000058e22e03c4d6f88b861955be0116cabe1657058f0c655011789be165705b18c6550008cabecb5705807864d5c1786319548b20000382
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 640088877) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x78abed37db0cab1951e26cabf1378f0cc318c6300018000), (unpackWindows 6 3 5 0x8b8008b590e45900020000), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 640088877) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 744689557
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c10c30730c130cf03001000c0f03000cf33001
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033300f8033e30cf8c032cf30430cdcc334003e
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 744697237
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c100c34fc010f0073c01003043001cc004f030000c3c0303c0300c01
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3000fbc03ecc0cc033230ccb30cdf0c3430cd300cbc332
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 744697257
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30d0030700c1cf007cc010f004fc01c3004300103004f00c000c0f030f0004cc01
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3cc0cc30f3000f8c332f0cc8303300ccb0032300c830cd30c37c30dcc3370332
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 744697277
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d30c373c013f00400c10c0040c01000c0f0303c0303c01
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc332000fb3033f00c803320c33730cd300c8c332
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 744697357
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d0c03400c10f0073c01000343001cc004f00c000c0f030000040c01
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cc303330cc8003ecc0cc0032300c830cd00c34c30dcc3340332
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 744697377
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30df0c3400c1cf004fc0100c34f00103004f00c000c0f0300c0043c01
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f30c0fb303ecc0ccc332f0ccbc032cc334c03200cc8003e
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1115M : Machine 4 := unpackMachine4 744697437
noncomputable def c1115tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb5806e9b8856e000e6e16b5806e9b8bad6000e6e215b800058c5ad6000e6e2b7580039b8bad60001632b7580001805ad600016316b58000180000000006008748000180bad60000602b75800058c
noncomputable def c1115tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856f373a6e16b58e6e9b8bad7373a6e215bb9ce9b85ad7373a6e2b75cdce9b8bad6e73a6e215b8dce9b85ad6e73a6e2eb58dce9b8856e01ba6e16b58dce9b8add6373a6e2b75b9ce9b8
noncomputable def c1115tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479118776) c1115tllll c1115tlllr
noncomputable def c1115tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd601ce6e215b80739b85ad601ce6e2b75ce6e9b8856f39ba6e2eb580739b85ad739ba6e2b75ba6e9b8856ee9ba6e16b5ba6e9b8add639ba6e215b8e6e9b8bad6e9ba6e2eb5ce6e9b8
noncomputable def c1115tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbad639ce6e2b758e739b8856f374e6e2eb5cdd39b8add7374e6e16b58e739b8856ee74e6e2eb5b9d39b8add6e74e6e215b8dd39b8bad6374e6e2b758dd39b85ad6e74e6e16b5cdd39b8
noncomputable def c1115tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564021688) c1115tllrl c1115tllrr
noncomputable def c1115tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3209832098232) c1115tlll c1115tllr
noncomputable def c1115tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ad601b9732eb5806e5ccadd6000d7316b580035ccbad6000d73215b80035ccadd739ce6e16b5ce739b8bad739ce6e2b75ba739b85ad6e9ce6e2eb5ba739b8856ee9ce6e215bce739b8
noncomputable def c1115tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856f37397316b58e6e5ccbad7373973215bb9ce5cc5ad73739732b75cdce5ccbad6e73973215b8dce5cc5ad6e739732eb58dce5cc856e01b97316b58dce5ccadd63739732b75b9ce5cc
noncomputable def c1115tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479117772) c1115tlrll c1115tlrlr
noncomputable def c1115tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd601cd73215b80735cc5ad601cd732b75ce6e5cc856f39b9732eb580735cc5ad739b9732b75ba6e5cc856ee9b97316b5ba6e5ccadd639b973215b8e6e5ccbad6e9b9732eb5ce6e5cc
noncomputable def c1115tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbad639cd732b758e735cc856f374d732eb5cdd35ccadd7374d7316b58e735cc856ee74d732eb5b9d35ccadd6e74d73215b8dd35ccbad6374d732b758dd35cc5ad6e74d7316b5cdd35cc
noncomputable def c1115tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564020684) c1115tlrrl c1115tlrrr
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3209832097228) c1115tlrl c1115tlrr
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292319730104) c1115tll c1115tlr
noncomputable def c1115trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb5800372d690e000f4956b5800372d011a3d6204404680002010000000c8048d2007ac1dadd739cd7316b5ce735ccbad739cd732b75ba735cc5ad6e9cd732eb5ba735cc856ee9cd73215bce735cc
noncomputable def c1115trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856ee739cb56b5cdce72dbad6e739cb615b8dce72d5ad6e739cb6b75b9ce72dbad63739cb615b806e72d5ad63739cb6eb5806e72d856e000dcb56b5806e72dadd601b9cb6b758dce72d
noncomputable def c1115trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986478679853) c1115trlll c1115trllr
noncomputable def c1115trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd739b9cb615bce6e72d5ad739b9cb6b75ba6e72d856ee9b9cb6eb5ce6e72d5ad6e9b9cb6b758e6e72d856e39b9cb56b58e6e72dadd73739cb615bcdce72dbad639b9cb6eb5ba6e72d
noncomputable def c1115trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbad7374dcb6b75cdd372d856ee74dcb6eb5b9d372dadd6e74dcb56b5cdd372d856e374dcb6eb58dd372dadd6374dcb615b807372dbad601cdcb6b75807372d5ad6374dcb56b5b9d372d
noncomputable def c1115trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560549996333) c1115trlrl c1115trlrr
noncomputable def c1115trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3209898551085) c1115trll c1115trlr
noncomputable def c1115trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11aed62104046cf58841add739cdcb56b5ce7372dbad739cdcb615bce7372dadd6e9cdcb56b5ba7372dbad6e9cdcb6b758e7372d5ad639cdcb6eb58e7372d856e39cdcb615bba7372d
noncomputable def c1115trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c2a01cf575b0a8dd3d5d6c2ae9bb575b0acdced5d6c2a39bb575b0ace6ed5d6c2a373b5748d84e7ac556c2a01bb5748d80e7ac552360e76b1548d84ddac552360e9eb155b0ab9ced5d
noncomputable def c1115trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 607752399957) c1115trrll c1115trrlr
noncomputable def c1115trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x236139eab89a438000483236039eab888d839daae22361376ab888d83a7aae2236001eab888d2000038200080001a39b0aba73d5d6c2b374f575b0a8e73d5d6c2b39cf5748d80ddaae2
noncomputable def c1115trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c2ae9cefadb0ace73beb6c2b374efadb0a8dd3beb6c2ae74efadb0a8e73beb6c2b39bafadb0a8e6ebeb6c2ae9bafadb0ab9cebeb6c2a01bafadb0a8dcebeb6c2b373afadb0a8073beb
noncomputable def c1115trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858244459499) c1115trrrl c1115trrrr
noncomputable def c1115trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858305080669) c1115trrl c1115trrr
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292386182957) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292319729100) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x139e9d3d0e7a9bb4e7686ed007a9ce6e9cc739cdd373a6374c039ce6e74dc39ba6e739ce1b9c01b80018000), (unpackWindows 11 3 5 0x10addb0a91b0011b5baeeb5ad6b690e46900020000), c1115t⟩
theorem c1115tllll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tllll.values = true := by
  decide +kernel
theorem c1115tlllr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlllr.values = true := by
  decide +kernel
theorem c1115tlll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479118776) c1115tllll c1115tlllr (by decide +kernel) c1115tllll_closed c1115tlllr_closed
theorem c1115tllrl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tllrl.values = true := by
  decide +kernel
theorem c1115tllrr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tllrr.values = true := by
  decide +kernel
theorem c1115tllr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564021688) c1115tllrl c1115tllrr (by decide +kernel) c1115tllrl_closed c1115tllrr_closed
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3209832098232) c1115tlll c1115tllr (by decide +kernel) c1115tlll_closed c1115tllr_closed
theorem c1115tlrll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlrll.values = true := by
  decide +kernel
theorem c1115tlrlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlrlr.values = true := by
  decide +kernel
theorem c1115tlrl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479117772) c1115tlrll c1115tlrlr (by decide +kernel) c1115tlrll_closed c1115tlrlr_closed
theorem c1115tlrrl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlrrl.values = true := by
  decide +kernel
theorem c1115tlrrr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlrrr.values = true := by
  decide +kernel
theorem c1115tlrr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564020684) c1115tlrrl c1115tlrrr (by decide +kernel) c1115tlrrl_closed c1115tlrrr_closed
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3209832097228) c1115tlrl c1115tlrr (by decide +kernel) c1115tlrl_closed c1115tlrr_closed
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292319730104) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trlll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trlll.values = true := by
  decide +kernel
theorem c1115trllr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trllr.values = true := by
  decide +kernel
theorem c1115trll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986478679853) c1115trlll c1115trllr (by decide +kernel) c1115trlll_closed c1115trllr_closed
theorem c1115trlrl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trlrl.values = true := by
  decide +kernel
theorem c1115trlrr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trlrr.values = true := by
  decide +kernel
theorem c1115trlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560549996333) c1115trlrl c1115trlrr (by decide +kernel) c1115trlrl_closed c1115trlrr_closed
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3209898551085) c1115trll c1115trlr (by decide +kernel) c1115trll_closed c1115trlr_closed
theorem c1115trrll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trrll.values = true := by
  decide +kernel
theorem c1115trrlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trrlr.values = true := by
  decide +kernel
theorem c1115trrl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 607752399957) c1115trrll c1115trrlr (by decide +kernel) c1115trrll_closed c1115trrlr_closed
theorem c1115trrrl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trrrl.values = true := by
  decide +kernel
theorem c1115trrrr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trrrr.values = true := by
  decide +kernel
theorem c1115trrr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858244459499) c1115trrrl c1115trrrr (by decide +kernel) c1115trrrl_closed c1115trrrr_closed
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858305080669) c1115trrl c1115trrr (by decide +kernel) c1115trrl_closed c1115trrr_closed
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292386182957) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292319729100) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 744697457
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304030dcf004fc01ff007f00103004f03c000c0f0300c0043c01
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3f0cc8003ecc0cfc03200ccb30cdf0c3430cd300c8c332
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 744697477
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856e3d6173175bbb585cc856f3d626e215bbb589b85d6f3d626e175b8f585cc856e3d626e215b800058c5d6e3d626e167480001800000000060087480001805d6e000163175bbb589b8
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175bbb5872d856eed61cb575b8f5872d690e000f496eb38003d25856e3d61cb40468f58811234801eb07404680002015d6f3d6173215bcf585cc0000000c806b75807ac1d
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292366804428) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd60000e08002000068e6c2bac4f575b0aeb0ed5dbaebac4f5748d20000382236189eb1548d861dac55add789eb154046cf58841856f3d61cb4046bb58841add7876b156ebaeb0ed5d
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebaeb13beb6c2bac4efaeebaeb0ebebbaea000efadb0a8003beb6c2bac3afac8d8627aae2690e000120c8d861daae2236001eab8ab75e1daae2add789eab8aeb38000483
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479168226) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605193008941) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313d61da00f53d61dac0f58d627ac380018000), (unpackWindows 12 3 5 0x856ebaddb0add7523600236b75dd67690e46900020000), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292366804428) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479168226) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605193008941) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 744697497
noncomputable def c1118tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaefa9ea6e215b807a9b8baefa76a6e215be9da9b8baee000163215b800058c000000006008748000180bad20000602ebb807a9b8
noncomputable def c1118tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x468f58811856fa9e973004680002010000000c80615be9da5ccbaee01e973215b807a5ccbaefa769732ebbea7a5cc
noncomputable def c1118tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292416227768) c1118tlll c1118tllr
noncomputable def c1118tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x215bea7a72dbaefa769cb615be9da72dbaefa9e9cb6ebb807a72d690e000f4957758003d25add6000f49615b807a72d
noncomputable def c1118tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b0abb4ed5d6c2a3d3b575775bb4ed5dadd6ed3b5757758f4ed5d011b3d621048d869dac552361a9eb156b758f4ed5d
noncomputable def c1118tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18986928193) c1118tlrl c1118tlrr
noncomputable def c1118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 606127762461) c1118tll c1118tlr
noncomputable def c1118trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd73d4f576b75bb53d5d6c2aed4f575775cf53d5dadd63d4f575b0a8f53d5dadd73d3b575b0acf4ed5d5dd63d4f575775bb53d5d
noncomputable def c1118trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17758003beb690e000120d7758000483add6000120c8d869daae223480000e08002000068e236001eab888d86a7aae2
noncomputable def c1118trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858327625053) c1118trll c1118trlr
noncomputable def c1118trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b75cf4ebebadd6ed3afadb0abb4ebeb5dd73d3afadb0a8f4ebeb6c2a000efad7758f4ebebadd63d3afad775bb4ebeb
noncomputable def c1118trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b0acf53beb6c2aed4efad775cf53bebadd73d4efad775bb53beb5dd63d4efaeb758f53beb6c2a3d4efaeb75bb53beb
noncomputable def c1118trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858327604203) c1118trrl c1118trrr
noncomputable def c1118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986478681067) c1118trl c1118trr
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612172291421) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a9eb4ed007a9ea6ed4c7a9cf4e769c3d380018000), (unpackWindows 11 3 5 0x10adeebbb61523600236b75aeeb690e46900020000), c1118t⟩
theorem c1118tlll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlll.values = true := by
  decide +kernel
theorem c1118tllr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tllr.values = true := by
  decide +kernel
theorem c1118tll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292416227768) c1118tlll c1118tllr (by decide +kernel) c1118tlll_closed c1118tllr_closed
theorem c1118tlrl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlrl.values = true := by
  decide +kernel
theorem c1118tlrr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlrr.values = true := by
  decide +kernel
theorem c1118tlr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18986928193) c1118tlrl c1118tlrr (by decide +kernel) c1118tlrl_closed c1118tlrr_closed
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 606127762461) c1118tll c1118tlr (by decide +kernel) c1118tll_closed c1118tlr_closed
theorem c1118trll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trll.values = true := by
  decide +kernel
theorem c1118trlr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trlr.values = true := by
  decide +kernel
theorem c1118trl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858327625053) c1118trll c1118trlr (by decide +kernel) c1118trll_closed c1118trlr_closed
theorem c1118trrl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trrl.values = true := by
  decide +kernel
theorem c1118trrr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trrr.values = true := by
  decide +kernel
theorem c1118trr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858327604203) c1118trrl c1118trrr (by decide +kernel) c1118trrl_closed c1118trrr_closed
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986478681067) c1118trl c1118trr (by decide +kernel) c1118trl_closed c1118trr_closed
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612172291421) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 744697557
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d0f0073c01003043001000c0f0303c0f00c01
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3000fb30330c3cc03320c33730cd300c8c332
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 744697577
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00d0c037300d000373c0100304c00d030043001cc004f03c000c0f030000043c01
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cf30f30c0cc30fecc3fb303330cc8c03200ccb30cd30c3430cd000c8003e
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 744705217
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e30cf03ec0c803e0cfb0c13304c0100c3c300304ccd
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 2024713217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3043c1cf04c0100c3c3003c00c1
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cc33c0c803e03f800f
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 3304713217
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f03200f8c3303070c100c3c303004ccd
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 4584713217
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3303c803e303f0c13334c0100c3c300307032
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 8424713217
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x590e000ec94004c6318d8011600008040000003201001f6936340004c9b18d800000000600874800018001163b49a40004b6318d8
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22c801da47c0003636483000118d920c00049b479322c80000e08002000058e000118c6c940025a4da2d000126c6cf56438000483
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56826661) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b4a318b631936369340018000), (unpackWindows 5 3 5 0x8b590e45900020000), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56826661) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 10984713217
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3043f01cfc0433010c0073001ccc04fff03cfc3f3f03c3c000303c0c3f030fc3c3fff0
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c83032cc0c8ffcd0ff373fcd300cb33cd3c33433cd0c33733c1cff07300dcc334f3cd
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccf30333c0ccc3fe33cf8c0fe33ff8cc3e300f80c3e33fcb3c32303c8c3f2000f8c33e
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcc33f33cf0fc3c0f0f33c3f3f0f0cc3c030f30c3cc00f0fcccff33cc03f330f
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xfcc3300), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 16104713217
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff03ec0c803e30cf0c13304c0100c3c300304ccd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 17384713217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80c100c3c3030070c1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffc33f3c803e30cfc3f
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 21224713217
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x590e000ec94004c6318d8011600008040000003201001f69b6340004cdb18d800000000600874800018001163b4da40004b6318d8
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22c801da67c0003636483000118d920c0004db479322c80000e08002000058e000118c6c940025a6da2d000136c6cf56438000483
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56826661) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b4e318b6319b6369b40018000), (unpackWindows 5 3 5 0x8b590e45900020000), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56826661) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 22504713217
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30730c1033043cc1cc00400c1000c0f0300c00430c1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f30cfb303300cfcc03ecc334c032000f8033e
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 744729537
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c130040c13ff03fccff3ffc33f0ff0f0f03f000c3c30cfc3cfc
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fe3ff43fdcff4c3dcf04fc133f7032
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 744769237
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cccfd03070c1c0c83cccf3000c00c3c300330c01
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 744769257
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3043c130043cccf300c103303f0cfc00f000c3c30c3c30cc
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fe3ff4cfd0ff4c3d3f0403d03f7032
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 744769277
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300f80fe33f70c130f703230043cccf300cc00c3c30c3300c1
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 744769337
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccccffc0c0cc03fc033f0ccfc03ff0cfcc00f300fcc03330000c0f030cccc003f0
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf040fc1cf3040cc10f30433c10c307300100304cfcc30f300fcc0c00730c1
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd03ff4cffd0cff43cfdcf3f733fd033f430fdcc3f7333dcff07303dcfcf4ccfd
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 744769377
noncomputable def c1136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcc03330cc00c3c30f033ccc
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7fc130f4cfd3307cc1f0040c1c304fc1
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1136tll c1136tlr
noncomputable def c1136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb03e30fbc3e3ccbf32c0c8332ccc803e
noncomputable def c1136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tll.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tlr.values = true := by
  decide +kernel
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trl.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trr.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 744769397
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073ccc3303cc3007ff0cfc0ff0f3c0030f0c0cf00fc00cc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccf3fec3f83fe30cc03e3ff70320ff4fc130f4cfdcff40fe
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 744769437
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f8cfd30040c1c307cfd
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 744769457
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cf0c133f7032cff0c0100c3c300ff00c1
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 744769477
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004ffcfff0c01f3f03fc00c3c3033f33fc
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfc3e33fbcfef3f7032c307c3d33f403e
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 744769537
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04c010ff33fc0304ff003f03f000c3c30cfc30fc
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd3f04c3d0ff7032
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 744769557
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04c0103070c1c3f03fc00c3c3003f33fc
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0fe0ffb3fec0c803e30f4cfd3ff40fe
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 744777217
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f73c13f04c3d03070c100c3c3030043c1
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0fe0ffb3fec0c803e0ff73fd3ff40fe
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 744785217
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe30cf03200f83fe03070c100c3c303004cfd
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 4584793217
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf30cc03e03f80cf33f70c130f4c0100c3c300307032
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 16104793217
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03200f8c3303070c100c3c303004cfd
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 17384793217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c3030070c1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff30cccfff0f8cfef3fbcff
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 18664793217
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e33f7cfdc0c80c100c3c3030070c1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 22504793217
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff73c13f04c3d03070c100c3c3030043c1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0ffb3fe00f80fec3f8c33
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 23784793217
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f23ff7ffdc0cb0c133f4c0100c3c300307cfd
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3ff8c3300f83fecff8cff
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1064689257
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf032330400d00f8c0103040cc00c3030c3330c1
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1064769257
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040cc00c00f0c3c30cc
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f0403d30f403e
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 8744641297
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003c03e3307032c0f8c0103040cc00c3030c3330c1
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1064657337
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc0ccd300c8003e0c00400c1000c0333030330030d
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1064665337
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c1cc00400c1c0304c0cc000c03330cccc03001
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc033ec0cf8003ec3334cccd300c8c03e
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1064689337
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30730010030430c1cccc0c0cc000c003300ccc03001
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc03e00cf8c33e33334c0320f3073cc103334003e
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1064729337
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc8040024f0ab6c011a000080404dce78554013604e155004da67855400089c2adb08d72673c44011b39e2ae08d70133c442348002707000000001800001855aa400468138a90011a99e2ae08d74e73c44
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae8ce739e36ba204ce78dae8a6739e3690e000120c8d74e788aa00098559b59ae880099e3235c04e22a88d2000038200080001a38046a70a75900089c576d40024f15db5011b3c29d648d726788aa
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44913153) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e133c0138c2ad39cd33981339e149c280048000), (unpackWindows 5 3 5 0x11ae011a46900020000), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44913153) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1064737337
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c10ccf400c10c00730013c307f330303333330000c033303ccc3c0cc
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03ecc0ccc0323f3f7fcfd000fbccfd0f3f40cfd3ccf7f33d333f73cfd
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 1064745337
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c1033f400c10c00730013c307f330303333330000c033303ccc3c0cc
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33ecc0cf333ef00f8333e3ccfbfcfd300cb3cfdf33f43cfd3f3f4003e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1160M : Machine 4 := unpackMachine4 1064769337
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30330cccc0ffc333f003fc33ff000fc03f30cfcc33330000c0333003cc033f0
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff43ffdccff73cfd0cff40ffd333f730fd033f73f3dcc0f7333d0c3f43cfd
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1064777337
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33033003f80cfe300c800fd033f4003e0c0f400c100f04c0cc000c033300c004333d
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 2344641357
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c070cc00c30300330c01
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e30cf0f2330703203c803e
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 3624641357
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0700100c00ccc330c01
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30cc0f2c304032c0cb0f2
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 4904641357
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c3303cb0c1c0cb0f23c04301cc070cc00c00cc30040c1
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 8744641357
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001300430103330cc00c000cc030001
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3c803e30cf03203070c100c80f2
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 11304641357
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30cf0f2c0c80f200f80c1cc04f01300403003330cc0c070c1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 16424641357
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc04c0100c00ccc333c01
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e30cc0f203070c1c0cb0f2
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 21544641357
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f00f8c3303cb0c1c0cb0f23c04301cc070cc00c00cc30040c1
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1064649377
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf30ccc0f300cc00c3030c0330cc
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34c0d3334cc130040c1c304fc1
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1169tll c1169tlr
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcfc33cff8c3333cf33ec0f833e3cc8c320ccb33200fb0fe
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1064657377
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013f30001c0043cc00c00ccc3333cc
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc33400dc304cc13f0700d
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303eccc8f3200fb032cf34fcd00c8332
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33ccfb0fecff8cf3
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1064665377
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd3f070c13304c0d30073cc3f330cc00c00cc0f300c1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3ccfb03e0cf8f320ccb33200fb0fe
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1064689377
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300d0cf0733c10c30730010030730c1ccf3330cc0cf30c0cc000c0c00c0c3303001
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0ccf0f3303f80f3e33cfb303300cf8003e300f833320c0cb3032cccc8c33e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1064697377
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3303fb3033000f8c0320ccc80f3e3003400c10cf0433cc000c0c0cc0c007300d
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1064705377
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd3f070c13304c0d30073cc3f330cc00c00cc0f300c1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3ccfb03e0cf8f320ccb33200fb0fe
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1064729377
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcc03330cc00c3c30f033ccc
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7fc130f4cfd3307cc1f0040c1c304fc1
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb03e30fbc3e3ccbf32c0c8332ccc803e
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1064737377
noncomputable def c1176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c013f33fcc30043cc00c00ccc3333cc
noncomputable def c1176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f4fc1c304cc1f307fc1
noncomputable def c1176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1176tll c1176tlr
noncomputable def c1176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33efcc803ec0fb332fff70320cc8f32
noncomputable def c1176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1176trl c1176trr
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tll_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tll.values = true := by
  decide +kernel
theorem c1176tlr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tlr.values = true := by
  decide +kernel
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1176tll c1176tlr (by decide +kernel) c1176tll_closed c1176tlr_closed
theorem c1176trl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176trl.values = true := by
  decide +kernel
theorem c1176trr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176trr.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1176trl c1176trr (by decide +kernel) c1176trl_closed c1176trr_closed
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1064745377
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f0073cc3f33fcc3333ccc00c00ccc3303cc
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfd3f07fc1c304cc1f304c3d
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03ef0f833e3ccbf32f0c8332ccc803e
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c33c3fbcfecffbc33
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1064753377
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c1ccf0430c1cc00400c1cc30433ccccf3030cc000c0c0cccc3303001
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c3ccc0fe03cf8cf3ecc0ccc03e00cfb3332300c83332000f8c33e
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1064769377
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f4ffd3f070c13304c3d30073cc3f330cc00c00cc0f300c1
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3ccfb03e0cf8f320ccb33200fb0fe
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1064777377
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13f30c0103043cc00c00ccc3333cc
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb3323ff70320cc8f32
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 1064785377
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303233f4ffd3f070c13304c3d30073cc3f330cc00c00cc0f300c1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff330cc3fecff8cf303f833eccf803eccc8f32c0fb0fe
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 1064649397
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c1cc30403c1003043001cc00430c103330ccf030330c0f0000c0c030033c0cccc
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333300ccc3333333f8c0fe033fb3033300f8c032000f8330d0c037300dccc3400fe
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 1064657397
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc004c0010c004cccc033330ccc0000700cccf3c000cc333c00030033c30cf00f3c0c0cc
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300dccf04000d30f0403c1c0f0433c10f3040cc13330430c1c0304c0c1cc3073cc1
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1183tll c1183tlr
noncomputable def c1183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f8003ec00fb003230f340032300c803cd033370ccd00334030d0cc37330dc033703cd
noncomputable def c1183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333330ccc333300ccc3033cc0cf0333c33f8c0fe033f800fec0cf8c33ec03f8ccfe
noncomputable def c1183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1183trl c1183trr
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183trl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183trl.values = true := by
  decide +kernel
theorem c1183trr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183trr.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1183trl c1183trr (by decide +kernel) c1183trl_closed c1183trr_closed
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 1064689397
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1068c8040024a1282c01160000804000000320122c80025c7000225cd82c00000000600000360d18000012834600002361282c
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4250693590e000120c045812e6930000e6c1a4c002360d58e011709424d48b20000382000800016380024a0d58e
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18716756277) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2509361284a0e6c00974a0d6c1a97340048000), (unpackWindows 4 3 5 0x11645900020000), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18716756277) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 1064697397
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45800020100189a4e9100064e93a440018fb4e9108b20009a1c000000006000004e8f1800000fb3c600002268fb2c
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45d274d3d00093a6b0b40023edac2d011604d34f40005b586110001478c80400059e320100014d61844002269ac2d
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x63eda8e20008fb3d638006269a8e200193a6a388002268f58e011747db4f48b20000382000800016380024e8f58e
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32347da7ac0c8d2749eb032369d27ac0005a747b3011604d1e4c00051f6793000149d1ecc0c881349eb
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1529947882627) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18751114557) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xfb6a74d269aa3ed69d293a01347da73a4d349becf9d1e9a3c0048000), (unpackWindows 5 3 5 0xc011645900020000), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1529947882627) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18751114557) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 1064769397
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf04300100304c0cc000c00cf0003300ccc
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf303300ccc00fe0ccf4c032000f80cfe
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 1064777397
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333d0030403c10c0f40ccc000c00cf0303303001
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf303300ccc00fe033f4c032000f80cfe
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 1064785397
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccf303300ccc00fe300c8003e033f8303d0030403c1033300030033c0c0cc0c004333d
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1064689437
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c03cf00fcc33f300c3c03330cccc0f030000c3303000cc00f30
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1cc3043001cc00400c100cf0c33c300f3303c330f0c0fc
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd3033430cdcc337300dccc3433c10f3073cc1ccf073f0d
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfecc0cc0f3e33cf8c0fe300f8033e30f34c032000f8c33e
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1191M : Machine 4 := unpackMachine4 1064705437
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc33eccf803e3337032c0fb0c130040c103f0030f0c0c3cc3f0cc1
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 1064769437
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3f703200fb0c1fff0c010304cfd
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 1064777437
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04c3dc3043c1cf070fc3004c3c00c3c3003f00c1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fdc3f4cfdcff403e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 1064785437
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c3300f8cfdc0c83fe03070fc3004c3c00c3c3003f30c1
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 1064777457
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00fcc3f00c1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb03230f40fdc3f403e
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 1064649537
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cff30fc0ff0c01c0f33f03fc0cf000c30300fc00fc
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe3f343cdcf34c0dcf04fc13337032
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 1064657537
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xdcf04fc1c304c0103043c100040fcc3f33f000c03f03fc3001
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb03200fb0fe3f343cdcf370cd30340cd3334032
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 1064665537
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f040fcc3f33f000c03f03fc0c01
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ffb03200fb3cd33343cd3f3703e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 1064689537
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb3c804002266fb2d01160000804045a5957c00116c655f00000000320122e09632ab08b2000999c22e004b2ab00004df6790000000006000458133790000157d9e408b8318caac
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x957d96f9643800048322e0c6556f88b801335be22e096556f80024df65be22c80000e08045a66f8590116cabe165705a58c6555c160025935705812c6555c16c631954002000058e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590019373) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabed37d98caa5950266cabd337b18c4b1804b00048000), (unpackWindows 5 3 5 0x1170011645900020000), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590019373) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 1064705537
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc3f03fccff0ff000c03f0cfc00fc
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f04c0d33343c103070c133073c1
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb3323f370320cc8f32
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 1064729537
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307ffc30073fcf3f03fc3ff30fcf0f00fccfc0030f0c03f03fc0cfc
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb03200fb0fecff4cfd0ff4fc10f073c130f4ffd
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 1064737537
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1c307c0103043c1c3f3ff003f33f000c03f03fc0c01
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fefff73fd3ff7cfdf0f4cfd0ff7032
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 1064745537
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c13ff3ffc30070c1
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffdc0cbc320ff73fdf0f4cfdf3f4ffd
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c33f3f83fe03fb0fe33fb3fe
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 1064769537
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1cff0c01c3040fcc3f33f000c03f03fc03fc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fd30f4cfdcff403e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 1064777537
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc130f43c103070c1cf040fcc3f33f000c03f03fc0c01
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fdc3f4cfdcff403e
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 1064649557
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070fc00c303003f0c01
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3f803e3f04c0dc0cb03e
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 1064657557
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c00fcc3f0c01
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f04c0d00c803e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1064665557
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc1303403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1064689557
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c3040fc00c003cc0f30fc
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0f80fec3fb032cf04fc1303403e
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1064697557
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1000700100c00fcc3f0c01
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f80fec3f8032003700d3037032
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1064705557
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803e3037032c0fb3c1c3043c1300403003f30fc0304fc1
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1064729557
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040fc00c3c30f0f30fc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f04c3d33f403e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1064737557
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c304c0100c00fcc3f3c01
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f07fc130f403e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1064745557
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130f73c1c3043c13f07cfc30070fc00c00fc33f00c1
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccfe03fb0fef3fb032f0c8ffd0ff73fdfff403e
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1064769557
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc130f403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 1064777557
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00fcc3f00c1
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb03230f40fdc3f403e
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 1064785557
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc130f403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 2344641577
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1c0c80c1c304cc103f30fc00c3030c0f0c01
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03e30cfc0f3fcbff2f3c83f2cfc803e
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 4904641577
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c03e3fcbff2c0f83f2c307032300403003f30fc03073f2
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 11304641577
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cc1f30703230040c100c00fcc3f30c1
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff3e30ccccf0cfb33effc803ec0f8f3e
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 17704641577
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80c1c304c0100c00fcc3f3c01
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fc03ecfc8ff2ffcbc3e
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 1064649597
noncomputable def c1222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303c03f33f000c30300fc0ff0
noncomputable def c1222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cff0c010304cc1
noncomputable def c1222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1222tll c1222tlr
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfccc330ffb3fe33cc0fe00fb03e3f34ccd0f373cdc0cb0fe
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1222t⟩
theorem c1222tll_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tll.values = true := by
  decide +kernel
theorem c1222tlr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tlr.values = true := by
  decide +kernel
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1222tll c1222tlr (by decide +kernel) c1222tll_closed c1222tlr_closed
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 1064657597
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c3f03fccff0ff000c03f0cfc00fc
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034fc100343c130040c1c3073c1
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcd00c83cd03370cd33373cd
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8c33
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1064665597
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff330cc3fecff83f303f803ec0f8fcd0f373cdc0cb0fe
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 1064689597
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10c3340ffc0c00400c100cf00f3c000c003f003fc0c0fc
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3033033cc33f3000f803fe0cf343fcd300c80ffe
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 1064697597
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3430cd003040fc100c340ffc0c004c0fc000c00ff000ff00c01
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff3cc0cc30f30cfcc003e00ff803320ff34c03203cc80ffe
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1064705597
noncomputable def c1227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30730010030430c103ff0cffc000c00ff0303f03001
noncomputable def c1227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd0c33730cd0cf373fc1ccf040fc10ff07300d
noncomputable def c1227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1227tll c1227tlr
noncomputable def c1227trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe30cf80f3e33cf8c03ecff34c032000f8033e
noncomputable def c1227trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3ccfcc0ff30ffcf303330ff80ffe33ff833f3
noncomputable def c1227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1227trl c1227trr
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1227t⟩
theorem c1227tll_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tll.values = true := by
  decide +kernel
theorem c1227tlr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tlr.values = true := by
  decide +kernel
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1227tll c1227tlr (by decide +kernel) c1227tll_closed c1227tlr_closed
theorem c1227trl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227trl.values = true := by
  decide +kernel
theorem c1227trr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227trr.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1227trl c1227trr (by decide +kernel) c1227trl_closed c1227trr_closed
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1064769597
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff330cc3fecff83f303fb03200fb3fd33f43fd3ff70fe
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1064777597
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c3300f8ffdc0c83fdc3f4cfdcff40fe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1064785597
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400c103f040ffc000c00ff0303f03001
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf30330cfcc03fe0fff4c032000f80ffe
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1128649537
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c003c00c303003c0c01
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf03e03fb0fec3370323f04c0d033403e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 1128649597
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c303000f30c1
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0fe30cc0f300fb03e03370cdc0c80fe
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 21608673217
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c00f0c3c30c1
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fec0ccc3300fb03e03370cdc0c80fe
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1128689217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c10c30730c1cccc03001000c003300ccc33001
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc03e00cf8c33e33334c032cf304c0cd03334003e
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 2408697217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c30430100c30303007301
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e30cf0f2c33703203c803e
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 1128705217
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370320f370cd33373cd3034cc13f040c100c0c01c3040cd
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cff8c33f3cc33eccf803eccc8f32c0fb0fe
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 1128713217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340cc10f3073cc10030430c1000c03001cc00730c1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc3333300f8033e33334c032000f8c33e
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 1128729537
noncomputable def c1238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f33f000c3c300fc0ff0
noncomputable def c1238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc30073fc33f3cfc0ff0ffc
noncomputable def c1238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1238tll c1238tlr
noncomputable def c1238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c1238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fe3ff703200fb0fe
noncomputable def c1238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1238trl c1238trr
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1238t⟩
theorem c1238tll_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tll.values = true := by
  decide +kernel
theorem c1238tlr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tlr.values = true := by
  decide +kernel
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1238tll c1238tlr (by decide +kernel) c1238tll_closed c1238tlr_closed
theorem c1238trl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238trl.values = true := by
  decide +kernel
theorem c1238trr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238trr.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1238trl c1238trr (by decide +kernel) c1238trl_closed c1238trr_closed
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 1128769237
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc30070c1c33000c03333f000c03f03fc03cc
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fe3ff43fdcff70fd30f40fd33f7032
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 1128769257
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130043cccf300c103333f03fc30f000c00f00fc30cc
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb03200fb0fecff4cfd0ff40fd00f4c3dc3f4ffd
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 1128769277
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10f300ccc3333f000c03f03fc33cc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 1128769337
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30330cccc0ffc333f003fc33ff000fc03f30cfcc33330000c0333003cc033f0
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd03ff4cffd0cff43cfdcf3f733fd033f430fdcc3f73f3dcc0f7333d303f4ccfd
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 1128769377
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf330cc0f30ff000c03f0cfc00cc
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f73c103070c10f04fc1
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3323ccb0320ff73fd3ff4332
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 1128769397
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300133f30300130f30cccc00f300fcccffc00ff00ffc033f0000c003f0ccfc0c0cc
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf4c0fdcc0f43fc1cff07333dccf073cc10cf040cc10c30730c10f3040fc1
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33e000f8c03ecfff4cffd0fff4c032ccff73cfd0cff4ccfdcc3f40cfd0f3f40ffd
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccf30330cccc0f3303ff803fe30ff8c0fe03cf8cf3e333f8cffe
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 1128769437
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3cf0f33f000c3c300fc0ff0
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc33f3cfc0ff0ffc
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcf04fc1ff040fd
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3f83fecff803e3ff7ffdc0c80fe
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 1128769457
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 1128769477
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c1fff0c01f0043c1
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 1128769537
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 1128769557
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 1128769597
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c3300f8ffdc0c83fdc3f4cfdcff40fe
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 1128777217
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c80fdc3f403e3f043c1cf040c100c0c01c304c3d
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 8808793217
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c10f3073cc1cc30400c10c3040cc10c0043f30cfcc33330000c0333003cc33001
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f433fd333f730fd033f43cfd303f7333dcfcf73fc103f043fc1cc0f430fd
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fe333f803fe33cf8c33e03cf8c0fe300f8c032000f83ffd03ff4cffdcfff4033e
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3cc0cf3333cc3cf0ffcf33f303fcc03f333ffb30330cfcf3ff3
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 21608793217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdc3f4cfd30f73c13f040fdc304c0103073f000c03f03fc03c1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcc3f3cfcc0ffcffb0fe0ff803e3ff703203f8c33
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 1192689337
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c10330400c10c00730010c3043330cccc33030000c0303000cc0c00c
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fecc0cc033e000f8c03e30cf80ccd3333400cdcf307300d30334c032
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 1192689357
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8c0d00c803e0307001300700c00c000c00070c1
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 1192689437
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc1cc00400c10c3073330300f00330000c330300ccc03001
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fb3033300f8033e30cf8cccd300c8c0cdcf307300d03334003e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 1192689537
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303303cf8c0fe300cb300d00f34003e0330430010030430f0000c00f30300f033c1
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 1192689557
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c33c0fb03200f80fe33040c1c30703c00c003c3004c0d
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 15272713217
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0fcf00cfc03f30000c330300ccc0f0f0
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33343f0d30337300d3ffc0300100304330d
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1259tll c1259tlr
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc333f03cfcc03f0cccc0f33030ff3033303f80cfe033c80fcd0ff34c032000f80333
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 1192729537
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c130040c13ff03fccff3ffc33f0ff0f0f03f000c3c30cfc3cfc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fe3ff43fdcff4c3dcf04fc133f7032
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 1192769257
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040cc00c00f0c3c30cc
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f0403d30f403e
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1192769337
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30330cccc0ffc333f003fc33ff000fc03f30cfcc33330000c0333003cc033f0
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff43ffdccff73cfd0cff40ffd333f730fd033f73f3dcc0f7333d0c3f43cfd
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 1192769377
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fcc30043cc00c00ccc3333cc
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff4cfd3304fc130f7cfd
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1263tll c1263tlr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fccc33cff8ffe33cf0feccf80fec0fb3323cc803e0cf83fe
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 1192769437
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe30cf03200f80fe30f4cfd30040c1c307cfd
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 1192769537
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1cff0c01c3040fcc3f33f000c03f03fc03fc
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fd30f4cfdcff403e
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 1192769557
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc130f403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 1192777217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c80fdc3f403e3f043c1cf040c100c0c01c304c3d
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 2536641297
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c1c0c803e0f30c0100c000c03300c1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfccff303cf0f30fcc00f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 2536641337
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f03ec0c803e30cc0c1c30400c00c30303004cc1
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 3816689217
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f03ec0c803e30cf0c13304c0100c3030030400d
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 8936657217
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033cc032000fb303300304030d000c033300c0040ccd
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 8936665217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0030700c10c3043001000c03330cccc33001
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033f033ecc0ccc03e33334c032000f8033e
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 8936689217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c10c30730c1cccc03001000c003300ccc33001
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c033e30cfb3033300c8003ecf3040ccd33334c03e
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 8936713217
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033c0cf3cc0cc033300fcc0ccd300c83001000c0333000304003e
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 8936737217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333d3ccf7f0c100304f0c10ccf7f3300c0073330000c033303ccc33001
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033fc03e300c8003ecc0cf3cfd3f3f7ccfd033f4ccfd0f3f7fcfd
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 8936745217
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfdf33f7f0c100304f0c1033f7f3300c0073330000c033303ccc33001
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033ff33ecccf8f33ecc0cc003ef00fbfcfdcf3f4fcfd300c8333e
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 8936777217
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf033fb3033000f80cfd300c800fe0ccf403c10c0f43001000c033300030400fd
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 8936793217
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33033c003ecc0cc03f3003040cfd000c033300c004c032
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 10216649217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c1c30730100c0c010c04f01
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033c03ec0c80f2c3c8c33
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 10216689217
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c010cc073001cccc030010f0073c3000cc33030000c030300f0c03330
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd30334cc0dcf304c00d30c3730c10330400c10fc073f010c3043cc1
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33e30cf80c3e000f8c03e330f8c0f2333c8cc3233334c03230cc8c3f2
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33cc3cf3033f30cf3333f300fcf03f30f3cf0cf3333cf3cf330f
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 11496649217
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d300cb30c10cf0733c1cc00400c1000c0c0300c00430c1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfccf3f30333c3ccc0cf03cf8cf3ecccc8003e300f8c0fe
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 21736657217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d003700dcf070c10f04fc13004001c0073f000c03f03fc00c1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff0ff80fec3fb3fec0c8fcd00c83cdc334ccdcf3403e
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 21736665217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd0f073c13f04c0103073f000c03f03fc30c1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0ffb3fe30cf03e03fb032cf34fcd00fb0fe
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 21736673217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd3f043c1cf04c0d0304ff030043f000c0cf0cfc30c1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fccf3c0ff0ffc0cc3fecff80fec0c803ec3f8c33
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 21736713217
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3303fc0cf3cc0cc0f3300fcc0fcd300c83001000c033f000304003e
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 21736737217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dff04c3dcf070c10f04fc1f007ff030073f000c03f03fc00c1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcffb0fe0ff8c3300fbffdc0cb3fdf3f43fd3ff40fe
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 21736745217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff400c13c3f7f0fdfcfc03001000c033f03cfc3f001
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf3fefcffb3033000fbf03effff4c032f00c833fe
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 21736777217
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4fc10f073c130f4c0103073f000c03f03fc30c1
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0ffb3fe30cc03e03f8ffd0ff73fdc0cb0fe
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 21736793217
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd30f73c13f04cfdc304c0103073f000c03f03fc03c1
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3f33fcf0ff30cc3fecff80fec0c803ec3f83f3
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 23016649217
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c303030070c1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303fc0fec0c803ec0fb0fe
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1320969297
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3703200f8c0100c0cf003300c1
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 2600969297
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c130040c1c304cf003300f000c3030c3c0001
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe003c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 3880969297
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c1c3c0cf000c303003c00cc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe003c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 7720969297
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3703200f8c0100c0cf003300c1
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 9000969297
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c004c010304cf003300f000c3030c3c0001
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f800f00fb03e03fb3cd00c8c0dcf04fc10f37032
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 10280969297
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c1c3c0cf000c303003c00cc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe003c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 15400969297
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3703200f8c0100c0cf003300c1
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 16680969297
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03230c803e30040c100c0cf003303cd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 20520969297
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c1c3c0cf000c303003c00cc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03e03fb0fecf370323f04c0d0f3403e
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 21800969297
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3703200f8c0100c0cf003300c1
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 424969397
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c333f03fc000cccc30f000c303030c0cf0
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc130340c1c304cc1cf30c0103330cc0f30f01
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200fb032cccb0f20f373cd03370cd3334fcd
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cff80030cfb33ec3fb003
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 552969397
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03333f03fc300c03c30f000c3030ccc0cf0
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c13c040c10f333cc30070c1
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f8c32cccb0f23f3403233343cdcf37032
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c3f83fe0cfb33e03fb3fe
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 616969397
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0fc0400c10f0040fcc0c0043301033303ff0003303cf0000c030f00cfc003cc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0f030000c003e030f80c0330fc8c0f2333c8c332300c8cc3233cc8cff2
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1304M : Machine 4 := unpackMachine4 872969397
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8333c0c8cf23fc8c0103040cc00c0cf00f303cd
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1064969397
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03333f03fc300c03c30f000c3030ccc0cf0
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c13c040c10f333cc30070c1
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb332c3cb3f2cf34fcd3c34ccd0f37032
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3f83fe0cfb33e03fb3fe
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 1192969397
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03333f03fc300cc3c0cf000c3030ccc03f0
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c13c040c10f333cc30070c1
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f80f2c3c8cf23f3703233343cdcf37332
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3f83fe0cfb33e03fb3fe
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1256969397
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0333300c8003e033cc30010030400cc000c030f00333003cd
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1320969497
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c0fc0c83cdcf3403ec304c010304cf000c303003f0cc1
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 2600969497
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c130040c1c304cf003f00f000c3030c3c3001
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe303c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 3880969497
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703200f8c0100c0cf003f00c1
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 9000969497
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cdc0c803e30040c100c0cf003f000d
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 10280969497
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703200f8c0100c0cf003f00c1
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 15400969497
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff03200f8fcd0f373cdff340c13007c0103f003033c3cf0c3f30c1
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 16680969497
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfc30040fc00c0cf0f3c30fc
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c803e30fffcd0f373cd3f37032
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 20520969497
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f3703200f8c0100c0cf003f00c1
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 23080969497
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040fc00c303033c0c01
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f803e0f373cdc0cb03e
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 424969597
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0f0cf0cfc0ff0ccc0f3000c30300cc30f0
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc13f04f0103070c10ff33fcccf00fcc3f0c01
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1317tll c1317tlr
noncomputable def c1317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfc8fcdc0cb33233343cd3c340cdc3373cd
noncomputable def c1317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3c3fb3fec0f833eccf80c3
noncomputable def c1317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1317trl c1317trr
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317trl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trl.values = true := by
  decide +kernel
theorem c1317trr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trr.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1317trl c1317trr (by decide +kernel) c1317trl_closed c1317trr_closed
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 552969597
noncomputable def c1318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c03f33f03fc303c03c30f000c3030ccc0cf0
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c13c040c10ff33fc30070c1
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1318tll c1318tlr
noncomputable def c1318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200fb3323ccb0f23f3703233343cdcf34332
noncomputable def c1318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3c3f83fe0cfb33e03fb3fe
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1318t⟩
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tll.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tlr.values = true := by
  decide +kernel
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318trl.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318trr.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 616969597
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f343c0103ff030010fc0400fc033f03cf0000c030f00ffc003fc
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c0fc30000c0c0303c0ccff2000f8cf32300c8cc3230fc80c3e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 1064969597
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ff0c0f03f000c303033c33f0
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10ff33fc30070c1
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1320tll c1320tlr
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe33cf03ec0c803ecf34c0d33343cd3f340fe
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1192969597
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc3fc303c03f03f000c303033c33f0
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cff0c010304cc1
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0fcb3f23fc8fcd33343cdcf37032
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8cf3
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1256969597
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3cdc0c803e0ff0c0100c0cf003f00c1
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1320993237
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000300c1
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1320993337
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000300c1
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 1320993437
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f3703200f8c010304cf000c0c3000f00cd
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 1320993457
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000f00c1
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1320993477
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c100f00fc00c0cf0f3c30fc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00f8c3e033f032cf34fcdff34c32
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 1320993557
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000f00c1
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 1320993577
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff070fc133f04c0c10030700c103f04003cc0fc0c3f0cc3c00030c00c030f000fc03001
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033cc00f0033f03fec00f803fe30ffb00f2300c800f2c0f3430cdcc33403cd30f34003e
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 2664993217
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f03200f8003030400d00c0cf030043cd
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 3304993217
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100343c103070c1cf04cf000040f000c0c30c3c0c01
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03303fb0fec0cc032c0c83cd03370cdcf3403e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 3880993217
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f03200f80c100c0cf030043cd
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5224993217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f03043cd00c0cf03007032
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 5864993217
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cfc0c803e00cc0c10334cf000c0c3030043cd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 6312993217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f340fc10c33403cd0cfc03001000c030f000fc000c1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c000f3003c00cf00ff80033003c8c0f2000fb0033
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 7720993217
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c10c3c330f0000c0033030cc03001
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033c033e30cf800cf300c8003ecf30403cd30f34c03e
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 9000993217
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00ff8c00f003c803cd300c8003e03f0403010030403f0000c030f00c00430cd
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 10408993217
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300010c0073cf0333c03cf00000730f0033c300f0000c000f00c3c30cf0
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc37030dc0034300dcc03433c1ccf0703c1c030403c130f04000d
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fe303f8003ec0cc8c332003f80032300cb03cdccc3403cd30f340332
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0ccf3330c00cfc033c00c33030c0003c33f8ccfe3000c0cc3
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 10472993217
noncomputable def c1339tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c030430010f3c33cf0cc0040cf0c33c030f0000c0c0f0cc3c0ccf0
noncomputable def c1339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc37330dccf04300dcc03703c130f073cc1cc3043cc100f0433c1
noncomputable def c1339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1339tll c1339tlr
noncomputable def c1339trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf8c33e000fb003e300f80332c0ccb0032c0f34c3cd300c8c332
noncomputable def c1339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0ccf3330c00cfc033cccfe3000c0cfec03f8c0fec33f8c0c3
noncomputable def c1339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1339trl c1339trr
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1339t⟩
theorem c1339tll_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tll.values = true := by
  decide +kernel
theorem c1339tlr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tlr.values = true := by
  decide +kernel
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1339tll c1339tlr (by decide +kernel) c1339tll_closed c1339tlr_closed
theorem c1339trl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trl.values = true := by
  decide +kernel
theorem c1339trr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trr.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1339trl c1339trr (by decide +kernel) c1339trl_closed c1339trr_closed
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 10536993217
noncomputable def c1340tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0ccfc03cf0c33c0ccf0cf3c030f0cc3c300f0000c000f0303c00cf0
noncomputable def c1340tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c100f0703c130f043f01003043c01cffc030010cc0700c1
noncomputable def c1340tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1340tlll c1340tllr
noncomputable def c1340tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f370fcd00f3703cd30f37330d0fc373c0dcc0343c0d0cc373f0d
noncomputable def c1340tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc8cf32c0cc8c33203ccb0c32330c8c032000cb0032030c80332
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1340tlrl c1340tlrr
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1340tll c1340tlr
noncomputable def c1340trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f80003303f80cfec33f80c3e003f8cff2333c8c3f2000fb00fe
noncomputable def c1340trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f00c303c0f0f0333c0c0303c0c0f0c033000c0c033300cc303
noncomputable def c1340trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1340trll c1340trlr
noncomputable def c1340trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003c0c0fc3f0ccfc30003f03c330f0cccc30330f0cc300f0c0fc3
noncomputable def c1340trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3f0fcfc333c03cfc0f3c00cfc033c0f0f00c3f030fc3c3c0ccf
noncomputable def c1340trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199695) c1340trrl c1340trrr
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x330ccc00), c1340t⟩
theorem c1340tlll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlll.values = true := by
  decide +kernel
theorem c1340tllr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tllr.values = true := by
  decide +kernel
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1340tlll c1340tllr (by decide +kernel) c1340tlll_closed c1340tllr_closed
theorem c1340tlrl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlrl.values = true := by
  decide +kernel
theorem c1340tlrr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlrr.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1340tlrl c1340tlrr (by decide +kernel) c1340tlrl_closed c1340tlrr_closed
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trll.values = true := by
  decide +kernel
theorem c1340trlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trlr.values = true := by
  decide +kernel
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1340trll c1340trlr (by decide +kernel) c1340trll_closed c1340trlr_closed
theorem c1340trrl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trrl.values = true := by
  decide +kernel
theorem c1340trrr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trrr.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199695) c1340trrl c1340trrr (by decide +kernel) c1340trrl_closed c1340trrr_closed
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 10664993217
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00433010ffc03cf00cfc030010c3c03f30003c03c30000c030300ccc00cf0
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032030c80fcd0333403cd000c8330d0fc34300d0030403c10f03400cd
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1341tll c1341tlr
noncomputable def c1341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000ccc03003f8003e030f80cfe30fc8c0f2333c80f3200cc8c33233cc8cff2
noncomputable def c1341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf00c3c0f0f0333ccfc30003cccc333c0cc0c330f0c0c0f
noncomputable def c1341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c1341trl c1341trr
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341trl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trl.values = true := by
  decide +kernel
theorem c1341trr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trr.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c1341trl c1341trr (by decide +kernel) c1341trl_closed c1341trr_closed
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 10728993217
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0430010cc0433f0000c030f0033c03ff0
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80fcd300c83f0d00f04300d0cc3403cd
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1342tll c1342tlr
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3ccfc33330cc3c30033cc003003f80cfe33fc8c0f2333c8c3f2000f8c0c3
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 10856993217
noncomputable def c1343tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f0433010c0043c010fc043cf00cfc030f0000c000f0033c03ff0
noncomputable def c1343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8cf32330c8033230cc80fcd000c83f0d0f034330d00f34c032
noncomputable def c1343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1343tll c1343tlr
noncomputable def c1343trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc3033000c30033300c0c3e003f8cff2333c8c3f2000f80cfe
noncomputable def c1343trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0303c00cf0333cc3c333f0cc0c333c0c3f033330c000f
noncomputable def c1343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c1343trl c1343trr
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1343t⟩
theorem c1343tll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tll.values = true := by
  decide +kernel
theorem c1343tlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlr.values = true := by
  decide +kernel
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1343tll c1343tlr (by decide +kernel) c1343tll_closed c1343tlr_closed
theorem c1343trl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trl.values = true := by
  decide +kernel
theorem c1343trr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trr.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c1343trl c1343trr (by decide +kernel) c1343trl_closed c1343trr_closed
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 11048993217
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc37330d0c03400c100f07300d0c0043cf0cf3c330f0000c030f0033c33001
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f0ccf0033cc0f3333cf00cf033f8003e003f8033230f34c03230cc8c033
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 11176993217
noncomputable def c1345tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x22659000076e8000893f5517c800089ef5517c80000054551690000000000018000089000076900000001d516900008901d517c8
noncomputable def c1345tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4000edb25000003aa2d201000008aa2d20100089000002012265901fbd6e8226593f7bd6e822659ef7bd6e80000000003201
noncomputable def c1345tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 605113648404200) c1345tlll c1345tllr
noncomputable def c1345tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x226593f7aad5122659000ead512265901faad5100089eaa2a94500004eaa2fb2500089000ea945000893aa2a9452265900000d51
noncomputable def c1345tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4cb3a00007eaa4cb3a00000382000040000048e01132ef7adb6501132000edb650113201fadb65011323f7adb650112400000382
noncomputable def c1345tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 605117665160529) c1345tlrl c1345tlrr
noncomputable def c1345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18163628837) c1345tll c1345tlr
noncomputable def c1345trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x43aa2a8da00004000ea8da01132000ea8da0000401d514b64cb3a01fbdeaa4cb3a3f7bdeaa4cb3aef7bdeaa00004545514b6
noncomputable def c1345trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2265f00000a1f011323f554cfe01132ef554cfe0113200014cfe0113201faa8da011323f7aa8da01132ef7aa8da0113201d54cfe
noncomputable def c1345trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21116397786) c1345trll c1345trlr
noncomputable def c1345trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2265fef7aaa472265f01faaa472265f3f7aaa4700096ef55153f0009601d5153f000963f55153f2265f000eaa47226563f7bd53722656000fd5372265601fbd53700096000075370113201d51fab011323f551fab01132ef551fab226560000753722656ef7bd537
noncomputable def c1345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18906446069675) c1345trl c1345trr
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1349349876424362) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0xef7bd3f7bd01fbd000fdef5513f5515455101d51ef7aa3f7aa01faaeaa2a3aa2a000ea0000700000), (unpackWindows 5 4 5 0x2265901132000890000400000), c1345t⟩
theorem c1345tlll_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlll.values = true := by
  decide +kernel
theorem c1345tllr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tllr.values = true := by
  decide +kernel
theorem c1345tll_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 605113648404200) c1345tlll c1345tllr (by decide +kernel) c1345tlll_closed c1345tllr_closed
theorem c1345tlrl_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlrl.values = true := by
  decide +kernel
theorem c1345tlrr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlrr.values = true := by
  decide +kernel
theorem c1345tlr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 605117665160529) c1345tlrl c1345tlrr (by decide +kernel) c1345tlrl_closed c1345tlrr_closed
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18163628837) c1345tll c1345tlr (by decide +kernel) c1345tll_closed c1345tlr_closed
theorem c1345trll_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trll.values = true := by
  decide +kernel
theorem c1345trlr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trlr.values = true := by
  decide +kernel
theorem c1345trl_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21116397786) c1345trll c1345trlr (by decide +kernel) c1345trll_closed c1345trlr_closed
theorem c1345trr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trr.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18906446069675) c1345trl c1345trr (by decide +kernel) c1345trl_closed c1345trr_closed
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1349349876424362) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 11304993217
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34c0320fc34300d0cc3403cd003043ff00c0040cf0000c030f00cfc003c1
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf30fcccff30333cc033303cc00fe03cc8003e033f8ccf3
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 11368993217
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1cf3c03001cc0040cf0000c030f0cc3c03cf0
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc37300d0cc3733c1cc30403c10cf04300d
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8c03e003f8c33230f34c03200cc8003e
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333f00cf0333cccf3333f8c033303cc00cf
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 11496993217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc8003e300c83f0d00f3403320c03400c100f040cf0000c030f00c004330d
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf33fcc3ff30333cccf330fccc0f3033f8c0330c3cc33f3
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 11624993217
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3043c1cf04c0100c00f033c00c1
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c303cc0c0fecf3703200fb003
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 11944993217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34c0320030433010fc0403cd0c00433f00ffc030f0000c00c300f3c03c01
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c030303c0c0ccf000f8c3f233fc8c0f230cc8cf32333c80c3e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 12264993217
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c803e0ccc0c100c0cf030043cd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 12584993217
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34c0320fc34300d0cc3403cd003043ff00c0040cf0000c030f00cfc003c1
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf30fcccff30333c0f33303ccc033003f80cfe00cccccf3
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 14120993237
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f80ffc0c83cdcf3403ec304c010304cf000c30303030cc1
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 14120993277
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3703200f8c0100c0cf030300c1
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 14120993337
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cdc0c803e3030c0100c0cf000300c1
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 14120993377
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3703200f8c0100c0cf030300c1
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 14120993397
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f3703200f8c010304cf000c0c3030300cd
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 14120993437
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30040c1c304cf000c0c30f0c0c3c
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03fc0ff03233343cdcf3403e
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 14120993457
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03e03fffcdcf34fcdc0cb0c1f0040c130f003033c3cf030043cd
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 14120993477
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c130f0cfc00c0cf0f3c3cfc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fbc3e03ff032cf34fcdff37c32
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 14120993537
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c00fc303f030fc030f0000c03030cc0c330f0
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff070fc133f0700c1c03f03001003040fc1
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f3703cd30f3430cd0033700cd3033730cd
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fcc03f003fc003f00ffb03fe30ffb003f
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 14120993557
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f3703200f8c010304cf000c0c3030f00cd
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 14120993597
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3703200f8c0100c0cf030f00c1
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 15464993217
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ffcf3703200fb0c13034c0100c0cf003043cd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 16104993217
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03300ff0320f373cd00f80cdc304c0d300403030c0cf003070cd
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 16680993217
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03ff0323f37fcd00f83cd03070c1300403033c3cf0f0073cd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 18024993217
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c13307cc1f3c0c0100c303033c00c1
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fc03e3f37fcdc0cb03e
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 18472993217
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03070c10f34c0100c0cf0f3c3c01
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcc3eff3703200fbc3e
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 18664993217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c13337ccdf3c0c0100c3c3033c00c1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ff00f8c333f37fcdc0cbc33
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 20520993217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f003fc003e00f34c03200ff800c103f0403f0000c030f00c00430cd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21864993217
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03fb003c0c83cdcf3403ecf070c10f04c0100c0cf00304c0d
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 22504993217
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3043c1cf04c0100c0c3033c00c1
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03fb03300ff032c3343cdcf3403e
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 23080993237
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd0cf340fc10c00400c10c33400cc00f300ff0000c030f0000300fcc
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc00ff03ff8c03f303fc3ff2000f803f2300c830f20cfc803fe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 23080993257
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c80fcd0ff3403cd0033430cd0cf3400c103f30300103fc000300c3c003f000f300fc1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff300fc00ff00ffc0ffe000f803fe03fc830f200fc833f20ffc8003f
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 23080993297
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c830f20cf3430cd00f343fcd003040fcc0c0040ff0000c030f000f300fc1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff003fcc0ff30ffc03fe03ff83ff20cfc80ff2000f8c03f
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 23080993357
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff3430cd003040fc100f340fcc0c0040ff0000c030f000f300f01
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc00ff03ff8c03f303fc3ff2000f833f20c3c803f203fc803fe
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 23080993437
noncomputable def c1377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff030fc3c3f3f0fc03fc0f03c000c3f0300c3c3f03c
noncomputable def c1377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3343001003040fc10fff0fffc3cff3f3fc03ff3fffc
noncomputable def c1377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1377tll c1377tlr
noncomputable def c1377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8f0f2fc3c803f20ff34c032fc33403cd0cf3430f2
noncomputable def c1377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff003fcc0ff30ffcc03f000f803fe03ffbc03f
noncomputable def c1377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1377trl c1377trr
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1377t⟩
theorem c1377tll_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tll.values = true := by
  decide +kernel
theorem c1377tlr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tlr.values = true := by
  decide +kernel
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1377tll c1377tlr (by decide +kernel) c1377tll_closed c1377tlr_closed
theorem c1377trl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377trl.values = true := by
  decide +kernel
theorem c1377trr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377trr.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1377trl c1377trr (by decide +kernel) c1377trl_closed c1377trr_closed
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 23080993457
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd03f0430cd00f340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff833f20c3c803f20ffc80ffe
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 23080993497
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c830f20cf3430cd00f343fcd003040ffc0c0040ff0000c030f000ff00fc1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfff0fffcc3ff303fc30ff0cffc0ffe300fc003e0cfc83ff200ff800ff
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 23080993537
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd03f0430cd00f340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff833f20c3c803f20ffc80ffe
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 23080993557
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd03f0430cd00f340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff833f20c3c803f20ffc80ffe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 23080993577
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcd300c803cd03f0430cd0cf340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff80ff200fc833f20ffc80ffe
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 24744993217
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00400c1cc3c33f300c3c0300103cc03330cccc33030000c0303000cc03f30
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3333400cdccc373f0d3033433c1ccf043cc1cc3040cc1cf307300d
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33030cccfe33cf8c0fe3000c033e30cf8003e30f34c032300f80f3e
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffc33fc00ff03cff0f3fc03ff003f00cfcc3c33330c03c3000ff033f
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 25512993217
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c80ff200f3433cd0ff3400c103f040ff0000c030f00c00430cd
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc03f003fcc0ff00fcc33f300ff80ffe0c3cc3ff3
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 105009297
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b92000247400200edb250000000c8040448000201a612000080400036cd201525c004a8900001db6690225c004a890044800769000000000601d480000180a612001da412ea1db66e0
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b9476d92d92ea000084b525c001d2d9d4c000048e225c001d2d80021db64b6c2480000e09ca480ed75922480000e0949736cd5514ba8000f10489736cd551011203b5d64002000048e
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013266893605) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 10 3 5 0x1d4c25d4525c44b92e55309729202240020000), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013266893605) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 297009297
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012a2c000000006000458007690000076d9a400458000201
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea000084b8210000100e90400004037520000100c0021db65b622c80000e08002000058e22dc001d6d90840000403
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd4752045b8045d208821084200020000), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 553009297
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c30cf03fc000c3cc00f000c0330ccc30f0
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03373c13f04c0dc304cc13004f0103043c1
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f8332cccb0f23f3403233343cdcf37032
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c3c3f83fe0cfb33e03fb3fe
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 745009297
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13049db86c0011276e1b012e49db86c04b9386e1ae20980014b24011386e1ae1304e1b86b822600052c900001db8690000186e1a4004480076900000000060216980001804c12001da41c980014b24
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2370dc25726003b709609800edc25000803b7094000370d2014c12000287489800edc254c120000806098007a5d801120000804898007a5d84b9386e1b01304e1b86c0726001e97600000003201
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18490296000) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89200003824c12dc361852e480038694c1203b618530b0003d4d011203b6184044b70d8614b923d2dd06098370dc2501123d2dd04898370dc25725cdc37096097370dc257260dc370953048f4b741
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x826186e12d930b00009d3000986e12d88981db84b6826076e12d889861b84b68260001d2da097007a4ae2260001d2d8897007a4ae00080001239c98000048e725c01e92b80021db84b6
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238214833026) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590347295781) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf586e0edc370d01da001c0018000), (unpackWindows 12 3 5 0x4c2d04c1c981130825ce4b889726094b9202240020000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18490296000) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238214833026) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590347295781) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1389M : Machine 4 := unpackMachine4 937009297
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012a2c000000006000458007690000076d9a400458000201
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea00008cb8a52000120e91480004837522000120c0021db65b622c80000e08002000058e22dc001d6d92948000483
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd4752245b8045d2298a5294a40020000), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 1193009297
noncomputable def c1390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c333f03fc000c3cc0cf000c0330ccc03f0
noncomputable def c1390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03373c13f04c0dc304cc13004f0103043c1
noncomputable def c1390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1390tll c1390tlr
noncomputable def c1390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f80f2c3c83f23f3703233343cdcf37332
noncomputable def c1390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f3c3f83fe0cfb33e03fb3fe
noncomputable def c1390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1390trl c1390trr
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1390t⟩
theorem c1390tll_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tll.values = true := by
  decide +kernel
theorem c1390tlr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tlr.values = true := by
  decide +kernel
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1390tll c1390tlr (by decide +kernel) c1390tll_closed c1390tlr_closed
theorem c1390trl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390trl.values = true := by
  decide +kernel
theorem c1390trr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390trr.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1390trl c1390trr (by decide +kernel) c1390trl_closed c1390trr_closed
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 105009397
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c30300cc0f30
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3304fc130340c1cc30c013c070c1
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f0fec0f833eccfb3fe
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 169009397
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300c0c30ff00fc33f000300f0c3c333000c03303cc0cf0
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f073013c04c0100070010c040c1
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c833200cb032ccc83cdcf370cd3c340cd3334fcd
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecfc803e0cfb0fe
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 233009397
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c30cf03fc000c3cc00f000c0330ccc30f0
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c373c13f04c0dc304cc13004f0103043c1
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb0320ccb332cf34fcdc334ccd0f34032
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe000f00303fb0fec0f833eccf83fe
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 297009397
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11603be5a40003f4f2015c960002c7400200efd2d22e4005b0b00458000201000000006000458007790000077e9e400000003201
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22e0005998e0ca000040301160b6212d7060000a5b4210000100e8840000403000800016388b900075be000877e96f99440000403
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597537325954) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1dfa002c03bc0038000), (unpackWindows 10 3 5 0x20ca117222e0b830045b288a21084200020000), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597537325954) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 425009397
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cc0cf03fc033000c303030c3330
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc304cc13f04f010c3330c30040c1
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23f37032ccc83cd03370cd33373cd
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f33e00fb03e0cfb0fe
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 489009397
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc3c0cf03fc33303cc0c3000c30300cc00f0
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0400d33043c1cf04f010307001cc3000130070c1
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb3323f34032c0c8ccd0f340cd3034f0dc3373cd
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecfc803e0cfb0fe
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 553009397
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c3fc000cc0300f0c3c333000c03303cc0cf0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01c330c0103043c1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecccb0f2cfc8032c0cb3cd33343cd3f34c32
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 745009397
noncomputable def c1398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3033c0ff00cc333000c0c30f0c0f30
noncomputable def c1398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc304cc13f04f010c3330c30040c1
noncomputable def c1398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1398tll c1398tlr
noncomputable def c1398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23f37032ccc83cd03370cd33373cd
noncomputable def c1398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8033c0cf33e00fb03e0cfb0fe
noncomputable def c1398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1398trl c1398trr
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1398t⟩
theorem c1398tll_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tll.values = true := by
  decide +kernel
theorem c1398tlr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tlr.values = true := by
  decide +kernel
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1398tll c1398tlr (by decide +kernel) c1398tll_closed c1398tlr_closed
theorem c1398trl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trl.values = true := by
  decide +kernel
theorem c1398trr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trr.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1398trl c1398trr (by decide +kernel) c1398trl_closed c1398trr_closed
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 809009397
noncomputable def c1399tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f00f3c33f300c3c330f0cccc00f30000c003300ccc03f30
noncomputable def c1399tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30c03c30fff030030cc0c3cfc03ff03f3c033f0ccfc33ff0
noncomputable def c1399tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1399tlll c1399tllr
noncomputable def c1399tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f01cfc043301ccc04f3010f0073c010c00730013c004fc01
noncomputable def c1399tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc1cc03433c1ccf043fc1033043cc10030430c1cc3073cc1
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c1399tlrl c1399tlrr
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1399tll c1399tlr
noncomputable def c1399trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cd03f3403cd30f3433cd03334cccdccc373f0dcc3373ccd
noncomputable def c1399trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf32303c8c332f0cc8cf32f00c8cc320ff373fcd300cbcc32
noncomputable def c1399trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1399trll c1399trlr
noncomputable def c1399trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3e00cf8003e300f80c3ef0fc8cff2333cbccf230fcbcff2
noncomputable def c1399trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33cf0cc3033cc0cc0c33333f8c3fe03cf8cf3e303f8cffe
noncomputable def c1399trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1399trrl c1399trrr
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c1399t⟩
theorem c1399tlll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlll.values = true := by
  decide +kernel
theorem c1399tllr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tllr.values = true := by
  decide +kernel
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1399tlll c1399tllr (by decide +kernel) c1399tlll_closed c1399tllr_closed
theorem c1399tlrl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlrl.values = true := by
  decide +kernel
theorem c1399tlrr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlrr.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c1399tlrl c1399tlrr (by decide +kernel) c1399tlrl_closed c1399tlrr_closed
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trll.values = true := by
  decide +kernel
theorem c1399trlr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trlr.values = true := by
  decide +kernel
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1399trll c1399trlr (by decide +kernel) c1399trll_closed c1399trlr_closed
theorem c1399trrl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trrl.values = true := by
  decide +kernel
theorem c1399trrr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trrr.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1399trrl c1399trrr (by decide +kernel) c1399trrl_closed c1399trrr_closed
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 937009397
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c103304c00c000c00f300c3c03001
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cc30333c0cc0f3e00f34c032000f8c0fe
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3300), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 1065009397
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c3fc000cc0300f0c3c333000c03303cc0cf0
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c343c1cf04fc103070c1c330c013c04cc1
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 1129009397
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc000cc030f3000c0330ccc0cf0
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cf0fec0f833eccfb3fe
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 1193009397
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c3fc000cc030cf00fc333000c03303cc33f0
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01cf30c0103043c1
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3c8cf2cfcb032cccb3cd33343cd3f340f2
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 105009497
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b92a6d9ae0044d9b66b84b9366a9ae1c970012aa4011366a9ae0044a9b66b8000166d9a400001db66900000a6d9a40044800769000000000601d580000180ae12001da408970012aa4
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x236cdb25225cdb36c94897354db25757003b6c94002354db25725cd536c9400036cd2014b920002476b8480002014baa76d9b8004480002010000000c80400200edb25
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298382153400) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x80001239d5c000048e22480000e08044b6cd7594b92db35d6709200003820112d535d6404480ed7594b9203b5d6489736cd5554b92db35ca52ea8003c41725cdb355552e4b54d759
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c9759b64b64baa000212c00259b64b6225ca6d92d9c9729b64b6225d66d92d88971db64b6725c76d92d9c9759aa4b6725c001d2d889759aa4b6000876d92d800229b64b6
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590289597622) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964736568101) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x59b6536c76d9b66b54d01db66a80038000), (unpackWindows 9 3 5 0x3ab84baae4b889757094b9202240020000), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298382153400) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590289597622) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964736568101) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 297009497
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012aac000000006000458007690000076d9a400458000201
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea800084b8210000100eb0400004037560000100c0021db65b622c80000e08002000058e22dc001d6d90840000403
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd5756045b8045d608821084200020000), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 745009497
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4680002010000000c8048d90016cb493ea01f1eb2afa807c7ac236401f1f92afa800058c011a001e24259a800018000000000602ab4800018093ea00016300001e3a890
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b278003af37d5e000ebcdf5580004832364001db180021e3a6c66cb20002b6c04680f196923480000e0800200f1d356c9a0002c75f558003e256cb2000f954002000068e
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74781185) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e3a01e2001c0018000), (unpackWindows 10 3 5 0x1b2cd5f593ea46c9f57b64f011afaac0020000), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74781185) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 937009497
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012aac000000006000458007690000076d9a400458000201
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea80008cb8a52000120eb1480004837562000120c0021db65b622c80000e08002000058e22dc001d6d92948000483
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd5756245b8045d6298a5294a40020000), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 105009597
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc003cc0f0f3000c0330ccc0cf0
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0fec0f833eccfb3fe
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 169009597
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0cf03fc003c0cc333000c303030c0f30
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034fc1003700d03070c1ccf0c013c04cc1
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb3cd3f37032c334ccdcc34f0d03343cd
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f3fe030f0c30cfb33ecfc803ec0fb0fe
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 233009597
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc003cc0f0f3000c0330ccc0cf0
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0fec0f833eccfb3fe
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 425009597
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc003cc0f0f3000c0330ccc0cf0
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0fec0f833eccfb3fe
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 489009597
noncomputable def c1412tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf303c0fc33f03fc33303cc0c3000c30300cc0cf0
noncomputable def c1412tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04c0d33043c1cf04f010304301ccf0c01cc070c1
noncomputable def c1412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1412tll c1412tlr
noncomputable def c1412trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23f37032ccc8ccd0f340cdcc34f0dc3373cd
noncomputable def c1412trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc30ffb3fe030f33e03fb03ecfc803e0cfb0fe
noncomputable def c1412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1412trl c1412trr
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1412t⟩
theorem c1412tll_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tll.values = true := by
  decide +kernel
theorem c1412tlr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tlr.values = true := by
  decide +kernel
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1412tll c1412tlr (by decide +kernel) c1412tll_closed c1412tlr_closed
theorem c1412trl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412trl.values = true := by
  decide +kernel
theorem c1412trr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412trr.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1412trl c1412trr (by decide +kernel) c1412trl_closed c1412trr_closed
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 553009597
noncomputable def c1413tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc003cc0f00f0c3c333000c03303cc0cf0
noncomputable def c1413tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01c3f0c0103043c1
noncomputable def c1413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1413tll c1413tlr
noncomputable def c1413trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e3ccb0f2cfcb0320ccb3cd33343cd3f37332
noncomputable def c1413trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c1413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1413trl c1413trr
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1413t⟩
theorem c1413tll_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tll.values = true := by
  decide +kernel
theorem c1413tlr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tlr.values = true := by
  decide +kernel
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1413tll c1413tlr (by decide +kernel) c1413tll_closed c1413tlr_closed
theorem c1413trl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413trl.values = true := by
  decide +kernel
theorem c1413trr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413trr.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1413trl c1413trr (by decide +kernel) c1413trl_closed c1413trr_closed
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1065009597
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc003cc0f0cf00fc333000c03303cc33f0
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c343c1cf04fc103070c1cff0c013c04cc1
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1129009597
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033c3cc0cf000c0330ccc0ff0
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dcf04fc13034cc13c040c1c3043c1
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fe0cfb33e03f83fe
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1193009597
noncomputable def c1416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc003cc0f0cf00fc333000c03303cc33f0
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01cff0c0103043c1
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1416tll c1416tlr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e0fcb3f23fcb032cccb3cd33343cd3f370f2
noncomputable def c1416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1416t⟩
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tll.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tlr.values = true := by
  decide +kernel
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416trl.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416trr.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 41025217
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400c100f04300d0ffc03001000c030f0033c03f01
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe000f80c3e003f8c3f203f34c03203cc8cff2
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 7785033217
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c043f0cfc0ff003c30f000c303030c0cf0
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0d03370cdcf04fc1c304cc10f04c0d
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ecccb0f2cf34fcdc0cb3f2
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f303c3f83fecff8f03
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 10345033217
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c010cc040ff00ffc030010f3c003f0000c000f00c3c033f0
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd0cf343f0d0c3343ccd0c0343c0d0030403c103f04330d
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8cf32303c8ccf2030c8cc320ff340032300c8c332
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c000f0303c030f00ff80ffe030f800fe033f80f03
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 20585033217
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c34ccd0f34fc133043c1cf04c0d
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3030ffb3fe0c0cf03
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 23145033217
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f00ff80f03033c803cd300c8003e0c33400c103f0403f0000c030f00c0043ccd
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 7849033217
noncomputable def c1422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c133c0ff000c303030c0c01
noncomputable def c1422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34f0dcf04fc130340cd
noncomputable def c1422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1422tll c1422tlr
noncomputable def c1422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3f3030ffb3fe0c0cf03
noncomputable def c1422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1422trl c1422trr
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1422t⟩
theorem c1422tll_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tll.values = true := by
  decide +kernel
theorem c1422tlr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tlr.values = true := by
  decide +kernel
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1422tll c1422tlr (by decide +kernel) c1422tll_closed c1422tlr_closed
theorem c1422trl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422trl.values = true := by
  decide +kernel
theorem c1422trr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422trr.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1422trl c1422trr (by decide +kernel) c1422trl_closed c1422trr_closed
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 10409033217
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c000f000f80032300c800fe0c03400c100f0430f0000c000f00c00403cd
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 20649033217
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f010304cf000c00f0c3c0ff0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf34c0d0f073c13f04f0d
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803ecccb0f2cfcb03e
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf03cff8303cc0c03f
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 23209033217
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f010030430010f004330100fc033f0000c030f00f3c03ff0
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f343ccd00f3433cd0cc343f0d03f04300d0f03430cd
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1425tll c1425tlr
noncomputable def c1425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc80cf2333c8c3f233cc800f2300c8cc3230cc8c0f2
noncomputable def c1425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f03
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trl.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trr.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 7913033217
noncomputable def c1426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f0133c03f000c303030c33f0
noncomputable def c1426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd3034f0d0f073c13f040cd
noncomputable def c1426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1426tll c1426tlr
noncomputable def c1426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ec3c83f2c0cb33203cb3f2
noncomputable def c1426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f303c3f83fecff8f03
noncomputable def c1426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1426trl c1426trr
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1426t⟩
theorem c1426tll_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tll.values = true := by
  decide +kernel
theorem c1426tlr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tlr.values = true := by
  decide +kernel
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1426tll c1426tlr (by decide +kernel) c1426tll_closed c1426tlr_closed
theorem c1426trl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426trl.values = true := by
  decide +kernel
theorem c1426trr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426trr.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1426trl c1426trr (by decide +kernel) c1426trl_closed c1426trr_closed
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 10473033217
noncomputable def c1427tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c033f0000c000f00c3c00ff0
noncomputable def c1427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1427tll c1427tlr
noncomputable def c1427trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f203fc8c0f2333c803f2330c8c332000c8c032030c8cf32
noncomputable def c1427trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c0f030003c0c0f033f803fe000f80c3e003f80ffe
noncomputable def c1427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1427trl c1427trr
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1427t⟩
theorem c1427tll_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tll.values = true := by
  decide +kernel
theorem c1427tlr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tlr.values = true := by
  decide +kernel
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1427tll c1427tlr (by decide +kernel) c1427tll_closed c1427tlr_closed
theorem c1427trl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427trl.values = true := by
  decide +kernel
theorem c1427trr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427trr.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1427trl c1427trr (by decide +kernel) c1427trl_closed c1427trr_closed
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 20713033217
noncomputable def c1428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd3f04c0d33043c1cf04f0d
noncomputable def c1428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1428tll c1428tlr
noncomputable def c1428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33e0fcb3f2ccc80f2c3c803e
noncomputable def c1428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3030ffb3fe0c0cf03
noncomputable def c1428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1428trl c1428trr
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tll_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tll.values = true := by
  decide +kernel
theorem c1428tlr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tlr.values = true := by
  decide +kernel
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1428tll c1428tlr (by decide +kernel) c1428tll_closed c1428tlr_closed
theorem c1428trl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428trl.values = true := by
  decide +kernel
theorem c1428trr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428trr.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1428trl c1428trr (by decide +kernel) c1428trl_closed c1428trr_closed
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 23273033217
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd0cf340fc10c3343ccd03fc03001000c030f000fc000c1
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0ffe03c0c033f03fc8003e300c80cf200fc803fe
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 7977033217
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f010cc333000c303030c0cf0
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34fcd03370cd3f04c0d3c34ccd
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f0fecff8303c0f833ec3cb3f200fb33e
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c30fcc3c0cfcf0c00f030f0c30f0f00f
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 10537033217
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc043ff00c0043c01033c03cf0000c000f00c3c033f0
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c803cd03f3400320f034330d0030403c10c0343f0d
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f8c3f233fc8003e33cc8c0f200cc8c33203cc8ccf2
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c00cf0333c03cf03f0c000f033f80f0300f0c0c0f
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 20777033217
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83cdcf34fcd3034f0d0f073c13f04ccd
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1432tll c1432tlr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0f0fe0ffb3fe0cfb33ecfc803ec0f80fe
noncomputable def c1432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33fccfc0ffcf0c03f030f0c30f0f03f
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trl.values = true := by
  decide +kernel
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trr.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 23337033217
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c80cf20cf343ccd00f343fcd03f0430010030403f0000c030f003fc030cd
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc00ff00cfc0f3f033fc0f0300f0c03fe03fc8003e03ff80fc3
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 425033217
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0043c010fc043cf0000c00c300c3c03ff0
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333fc8003e030f8cf3203f34c032330c8c3f2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 8169033217
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1000700130070f033c0c3000c303003c0ff0
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3c340cdc33400dc0373c133043c13f04c0d
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf80fe00fb03e0cfb332c3cb0323f340320ccb3f2
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f3c0c00fc03cc030c0c0030ffb3fec00f303
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 10729033217
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0c0343c0d003043c010fc0403c10c0043cf00ffc030f0000c000f0033c00c01
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f003f8003e030f80cfe30fc80f3233cc8c03203f340032330c8cff2
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 20969033217
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013004f0133c0ff000c00f0c3c0001
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34f0d33343cd003700d0f073c13f04c0d
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb03e0cfb33ec3cb3f2c0c8332ccc803e
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcf0300ff03f300c303cff8003c00f303
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 23529033217
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc043f010c0040c010f00403f00cfc00cf0000c030f00f3c03ff0
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf230fc800f2303c80cf230cc80f32300c8cc3200cc8cf32
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0f03000fc0c3f033f803fe000f80c3e003f80ffe
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 1833033217
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44aecea35000803aec9404e2e6bb250000e68c80400000032010000e38c804044aecea1d271335cd7a004c2ece8d0271275cd7a000059cd1800000000060000059c71800112001d6400448000201
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9675309c0024d76773e274b9ae76804e2ece4c6e27403ae7680001d7671300096735238002000048e0009671d2388920000382271335db4e400259d1e610000bb38e080002ece692
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671253753145) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135d8ebb4d733ae6bb3ace6ae6b01d7671c0038000), (unpackWindows 5 3 5 0x9c271202240020000), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671253753145) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 3113033217
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7692000247400030e3201b39200024740448000201d6ac75c56e004b2e995b80000000c8049ab1d715b876ac001d6e35ab00075b8b3ac001d6e000000001800001461c600044800759026ac001d6e1dab1d715b8
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x134b8af565dad00ebd59d6b403af566ced00ebd59d59c03af56404d00ebd5926b403af56404b2e8c749d6ac0001d275ab00eb749b3ac0001d24044ae8c91d000803ae8975a480eb94576ac0001d249ab1d74749
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3686289901853) c1440tll c1440tlr
noncomputable def c1440trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd6b4001d2b89ad00074ae76b4001d2bb56700074ae00080001238002518748eb3b4001d2bb567000038222480000e09d67000038200094caf5649ad2e2bd5976b4b8af5675ad2e2bd59269275d25940002e8c382
noncomputable def c1440trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x134ba4ac9f5ad1d72b270009464ac9c9ad1d72b2776b4004ac9f5ad0012b2776b475cac9eced0012b27000075d184f5670012b27259c75d32c9dad1d714aed6b475c52b804d2e994aed59c03ae3489ad0012b27
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 664945497262) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087324593497) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5d3275d0eb8ae8c01d7461c0038000), (unpackWindows 14 3 5 0x35ad3b5a26b5676804d6b5676ac4d5aceb0096d59c02240020000), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3686289901853) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trl.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trr.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 664945497262) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087324593497) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 4393033217
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0f0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f003f8003e030f80cfe30fc80f3233cc80c32000c8c032330c8cff2
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 5673033217
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0fc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f0000c00fe033f80c03000f8c3f233fc8cc32300c80c3233cc80c3e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 8233033217
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1444M : Machine 4 := unpackMachine4 9513033217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0f0343f0d00f043f0100304300d0c0043ff00000430f0000c000f00f3c03c01
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f80f0333fc8cf3230fc80c32000c8c032330c8003e
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 10793033217
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f80f0333fc8cf3230fc80c32000c8c032330c8003e
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 12073033217
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0fc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f0000c00fe033f80f03000f8c3f233fc8cc32300c80c3233cc80c3e
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 14633033217
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc030f00f3c033f00ccc03f30000c030300f0c000f0
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0c0343c0d0cc3400c10f00433010fc0403c1
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1447tll c1447tlr
noncomputable def c1447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c8c33233cc8c0f2300c80c320333403cd03f34cc32
noncomputable def c1447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f00c0c0f03000fc00fe33fc8003e030f80cfe
noncomputable def c1447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1447trl c1447trr
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447trl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447trl.values = true := by
  decide +kernel
theorem c1447trr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447trr.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1447trl c1447trr (by decide +kernel) c1447trl_closed c1447trr_closed
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15913033217
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 18473033217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0fc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f0fc0c003f0f00c0cfe0c00c0f03030f8cff2000f8cf32030c8cc3230fc800fe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 21033033217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 22313033217
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 23593033217
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c000f00c3c033f0
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf230cc8cf32300c80c32330c800f2
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f03
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 24873033217
noncomputable def c1453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c010cfc03ff00c0040cf0000c000f00c3c03cf0
noncomputable def c1453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34330d0fc34300d0fc0400c100f043c0d
noncomputable def c1453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1453tll c1453tlr
noncomputable def c1453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f233cc8c0f2333c80332300c80c32330c8c332
noncomputable def c1453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc00c3000fc0cfe000f80c3e003f80f03
noncomputable def c1453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1453trl c1453trr
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1453t⟩
theorem c1453tll_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tll.values = true := by
  decide +kernel
theorem c1453tlr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tlr.values = true := by
  decide +kernel
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1453tll c1453tlr (by decide +kernel) c1453tll_closed c1453tlr_closed
theorem c1453trl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453trl.values = true := by
  decide +kernel
theorem c1453trr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453trr.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1453trl c1453trr (by decide +kernel) c1453trl_closed c1453trr_closed
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 617033217
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f343f010030403cd0ffc03001000c030f00f3c03c01
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03030f800030300ccff2330c8cf3230fc8003e
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 745033217
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3703200f8c0100c0cf03fc00c1
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 8489033217
noncomputable def c1456tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010001ae0c805305e1b36f84c16004dbe0045e1b36f80116000080409782986c0001eda61b00045800769000000000600000375c180001e0a61b00097b6986c0
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25e09b6164007b66d8597c174c3693400780ed859001e09b6164000530dd3d00134c374f4002366db2d000803b6cb4098026db2d0260d9b6cb5f058000a4d
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131780176413) c1456tll c1456tlr
noncomputable def c1456trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f861b35b602600a616d92f800135b603e0001d6d80f800135b603e186cd6d88b2000038200080001638004d30d8694c160053d85305e1b4f61011786ebdc4002375c58e
noncomputable def c1456trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4be186d30bc004cdb67c303e000530bd2f80014c2f03e186d30bc0001db6793000136d9e4c8bf530d9ea82fc000274a0bf530d9d2000186e920c00061bae27
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40859436470) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40725043289) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1bae61ba6d300a630da0014c366004e986b66d04da03b40038000), (unpackWindows 10 3 5 0x12f801f0026004bc007a60b011600240020000), c1456t⟩
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tll.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlr.values = true := by
  decide +kernel
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131780176413) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trl.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trr.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40859436470) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40725043289) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 21289033217
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc03f300c8003e303f833c1cc0343001000c030f00030403cd
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 873033237
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0ccccf20f370323fc83cc300400c00c0cf003300c1
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 873033257
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8333c0c8cf23fc80c103343cc00c0cf030043cd
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 873033397
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0ccf03233c8ff230040c100c0cf00f303cd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 11177033217
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8003efc30403cdf0f3730010030730f0000c030f00c004f0c1
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33fff330cfcff3f3fccf80f330ccfb333e3ccf8ff33
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 23977033217
noncomputable def c1462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc10cc343f010f00433010030433f00ffc03cf0000c030f000fc03001
noncomputable def c1462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc3203f343fcd3ff3403cd0cf343ccd0c334f0cd3f334f3cd
noncomputable def c1462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1462tll c1462tlr
noncomputable def c1462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe03ff80cfe000f80c3e00ff8ccf230fc8c0f233cc800f2033c8cff2
noncomputable def c1462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0fcfcf0ff3f3fc033f0ccfc3ff303ccc33f3030fc0f3f
noncomputable def c1462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1462trl c1462trr
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1462t⟩
theorem c1462tll_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tll.values = true := by
  decide +kernel
theorem c1462tlr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tlr.values = true := by
  decide +kernel
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1462tll c1462tlr (by decide +kernel) c1462tll_closed c1462tlr_closed
theorem c1462trl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trl.values = true := by
  decide +kernel
theorem c1462trr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trr.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1462trl c1462trr (by decide +kernel) c1462trl_closed c1462trr_closed
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 2345033217
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3001003070cf0333c03cf0c3cc030f0000c3003003cc00cf0
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0fc34c3c10cf04300d3330403c1303040cc1c330703c1
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe033fb0f3e003fb00fe000fb003e00f3703cd300c80f3e
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303cc00f0303f0c0f33ccc000f333f80f33c3ccf000f
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 3625033217
noncomputable def c1464tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c33c0ccf00f3c030f0000c000f0c03c00cf0
noncomputable def c1464tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330400c1c03040f010000700010c0070f01
noncomputable def c1464tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1464tlll c1464tllr
noncomputable def c1464tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc3f04cfc10ff0433c100f0703c130f040fc1
noncomputable def c1464tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f373ccd00f3730cd0fc373f0d0c3343ccd
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1464tlrl c1464tlrr
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c1464tll c1464tlr
noncomputable def c1464trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e00fc80ff2000f80032ccf343fcdcff34c032
noncomputable def c1464trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ffb0cfec03f8c0fe033f8ccfe
noncomputable def c1464trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1464trll c1464trlr
noncomputable def c1464trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c000fc003f0f33c3ff8cffe03ccccf33
noncomputable def c1464trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3c0f0fc3c3f030fc303ccc0f00c3cc30f
noncomputable def c1464trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1464trrl c1464trrr
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c1464t⟩
theorem c1464tlll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlll.values = true := by
  decide +kernel
theorem c1464tllr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tllr.values = true := by
  decide +kernel
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1464tlll c1464tllr (by decide +kernel) c1464tlll_closed c1464tllr_closed
theorem c1464tlrl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlrl.values = true := by
  decide +kernel
theorem c1464tlrr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlrr.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1464tlrl c1464tlrr (by decide +kernel) c1464tlrl_closed c1464tlrr_closed
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trll.values = true := by
  decide +kernel
theorem c1464trlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trlr.values = true := by
  decide +kernel
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1464trll c1464trlr (by decide +kernel) c1464trll_closed c1464trlr_closed
theorem c1464trrl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trrl.values = true := by
  decide +kernel
theorem c1464trrr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trrr.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1464trrl c1464trrr (by decide +kernel) c1464trrl_closed c1464trrr_closed
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 4905033217
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0030403c10c0340cf0000c000f00c3c03001
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f033f80f330003c003e000c8c03203cc800fe
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 6185033217
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0030403c10c0340cf0000c000f00c3c03001
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c0f330003c0cfe300c8003e003f80033
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 8745033217
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0fc3403c10fc0400c10c0343ff00c0040cf0000c030f00f3c03c01
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cfe030f800fe03cccc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 10025033217
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0c0343c0d003043c010fc0403c1000043cf00ffc030f0000c000f0033c03001
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03ccc000f003f8003e030f80cfe30fc8cc3233cc8c03203f340032030c8cff2
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 11305033217
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f80f3333fc8cf3230fc8c03203f340032330c8003e
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 12585033217
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f000cc00fe033f80f33000f8c3f233fc8cc3203f34c03233cc80c3e
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 15145033217
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0cc3430010030403c10fcc030f0000c030300ccc00cf0
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc0cfe00ccc0f33300c8003e003340ccd00f3400fe
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 16425033217
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400c100f04300d0ffc03001000c030f0033c03f01
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc0cfe03ccc003f33fc8003e03f34c03230fc800fe
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21545033217
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03cccc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 22825033217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0fc3403c10fc0400c10c0343ff00c0040cf0000c030f00f3c03c01
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03cccc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 24105033217
noncomputable def c1475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c030f0033c033f0
noncomputable def c1475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1475tll c1475tlr
noncomputable def c1475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf230cc8cf320ff34c032330c800f2
noncomputable def c1475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f33
noncomputable def c1475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1475trl c1475trr
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1475t⟩
theorem c1475tll_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tll.values = true := by
  decide +kernel
theorem c1475tlr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tlr.values = true := by
  decide +kernel
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1475tll c1475tlr (by decide +kernel) c1475tll_closed c1475tlr_closed
theorem c1475trl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trl.values = true := by
  decide +kernel
theorem c1475trr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trr.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1475trl c1475trr (by decide +kernel) c1475trl_closed c1475trr_closed
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 25385033217
noncomputable def c1476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c030f0033c033f0
noncomputable def c1476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1476tll c1476tlr
noncomputable def c1476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e030f8ccf230fc8cff230cc8cf320ff34c032330c8c0f2
noncomputable def c1476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f03ccc00f3033f803fe03ff80cf3
noncomputable def c1476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1476trl c1476trr
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1476t⟩
theorem c1476tll_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tll.values = true := by
  decide +kernel
theorem c1476tlr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tlr.values = true := by
  decide +kernel
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1476tll c1476tlr (by decide +kernel) c1476tll_closed c1476tlr_closed
theorem c1476trl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trl.values = true := by
  decide +kernel
theorem c1476trr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trr.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1476trl c1476trr (by decide +kernel) c1476trl_closed c1476trr_closed
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 8809033217
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f010304cf000c303030c0ff0
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd3f04c0d3c370cd
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cfb3f2c0cb332c3c803e
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cf33cff8333cccc00f
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 21609033217
noncomputable def c1478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c133c0ff000c00f0c3c0c01
noncomputable def c1478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34f0dcf04fc130340cd
noncomputable def c1478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1478tll c1478tlr
noncomputable def c1478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3330ffb3fe0cccf33
noncomputable def c1478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1478trl c1478trr
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1478t⟩
theorem c1478tll_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tll.values = true := by
  decide +kernel
theorem c1478tlr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tlr.values = true := by
  decide +kernel
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1478tll c1478tlr (by decide +kernel) c1478tll_closed c1478tlr_closed
theorem c1478trl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478trl.values = true := by
  decide +kernel
theorem c1478trr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478trr.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1478trl c1478trr (by decide +kernel) c1478trl_closed c1478trr_closed
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 3753033217
noncomputable def c1479tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb92000207404480002010000000c80400034e3201bba8001d6e1d8a00075b80000000060000049a71800112001d64318a00075b8
noncomputable def c1479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d7700ebc51c6280001d0404a2e4d741a3ae03add26eea0000741c6120002074044ae4d81d000803ae495d8a0000741
noncomputable def c1479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028432525341) c1479tll c1479tlr
noncomputable def c1479trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d7700074ae0000b934e08002000048e0009269d239d470000382763003af14718c00ebc5122480000e0b1470000382
noncomputable def c1479trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249b0a27bbb0004289dd8c0010a27c630004289c0001d726937630001d2bb18c00074ae251c75caed9d770010a27
noncomputable def c1479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224446727342) c1479trl c1479trr
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224447663185) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xeb92e4d01d7269c0038000), (unpackWindows 13 3 5 0x6318763177628ebe3147629775004a3aee251c02240020000), c1479t⟩
theorem c1479tll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tll.values = true := by
  decide +kernel
theorem c1479tlr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlr.values = true := by
  decide +kernel
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028432525341) c1479tll c1479tlr (by decide +kernel) c1479tll_closed c1479tlr_closed
theorem c1479trl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trl.values = true := by
  decide +kernel
theorem c1479trr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trr.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224446727342) c1479trl c1479trr (by decide +kernel) c1479trl_closed c1479trr_closed
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224447663185) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 5033033217
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c03fe03ccc0cf2300c800f2000f83ccd03f0430cd0c00400300c3c003f00030403cd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 6313033217
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcd300c803cd0c3343ccd0cf3430010030403f0000c030f003fc00fc1
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f033cc03f303fcc0ffe03ccc003e00fc80ff200ff800f3
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 8873033217
noncomputable def c1482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00433f00ffc03cf0000c00c300c3c003f0
noncomputable def c1482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf343ccd00f340fc10cc043f010030430cd
noncomputable def c1482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c1482tll c1482tlr
noncomputable def c1482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8c3320ff34c032330c8cf32
noncomputable def c1482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0f3300c3c03fe33fc8003e030f80ffe
noncomputable def c1482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1482trl c1482trr
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1482t⟩
theorem c1482tll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tll.values = true := by
  decide +kernel
theorem c1482tlr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlr.values = true := by
  decide +kernel
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c1482tll c1482tlr (by decide +kernel) c1482tll_closed c1482tlr_closed
theorem c1482trl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trl.values = true := by
  decide +kernel
theorem c1482trr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trr.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1482trl c1482trr (by decide +kernel) c1482trl_closed c1482trr_closed
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 10153033217
noncomputable def c1483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30043c010ffc000010c0043cf000fc030f0000c000f0033c033f0
noncomputable def c1483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cd0fc3430cd0f334300d0f03403c10fc0400c103f04330d
noncomputable def c1483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1483tll c1483tlr
noncomputable def c1483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c8ccf203cc8cf32303c8cc3200cc8c0320ff340032030c8c332
noncomputable def c1483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f03ccc000f0303c0cfe00ff80c3e33fc8003e003f80ffe
noncomputable def c1483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1483trl c1483trr
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1483t⟩
theorem c1483tll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tll.values = true := by
  decide +kernel
theorem c1483tlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlr.values = true := by
  decide +kernel
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1483tll c1483tlr (by decide +kernel) c1483tll_closed c1483tlr_closed
theorem c1483trl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trl.values = true := by
  decide +kernel
theorem c1483trr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trr.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1483trl c1483trr (by decide +kernel) c1483trl_closed c1483trr_closed
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 11433033217
noncomputable def c1484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c000f00c3c033f0
noncomputable def c1484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1484tll c1484tlr
noncomputable def c1484trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf2330c8c332000c8c032030c8cf32
noncomputable def c1484trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c000f0303c030f00ff80ffe030f800fe033f80f33
noncomputable def c1484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1484trl c1484trr
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1484t⟩
theorem c1484tll_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tll.values = true := by
  decide +kernel
theorem c1484tlr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tlr.values = true := by
  decide +kernel
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1484tll c1484tlr (by decide +kernel) c1484tll_closed c1484tlr_closed
theorem c1484trl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484trl.values = true := by
  decide +kernel
theorem c1484trr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484trr.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1484trl c1484trr (by decide +kernel) c1484trl_closed c1484trr_closed
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 12713033217
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33010ffc030010f00403f0000c030f00f3c033f0
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f343ccd003040fc10c33403cd
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc80cf2333c800f2330c8c33233cc8c0f2
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0f3300c3c0ffe000f80c3e00ff80c33
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 15273033217
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc03fe03ccc0cf200f34c032000f830cd003040fc100fc000300c3c03cf00c0043ccd
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 16553033217
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3043cc1003043f01cfc0430c10c0043ff0cffc330f0000c030f000fc33001
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34c3cd0f33430cdcc3373ccd0fc373fc1cc0340fc10cf0733c10ff073f0d
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f80cfe300f8cff2000f8cf3e033cb3fcd300c8cfcdccf340fcd0ff34c3f2
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfc0c3f330fcc33fcfccc0f330fccc0ffe00ff8c3fe33ff8c03f
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 19113033217
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3340fc10c3343001000c030f000fc000c1
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30f30f3cc03fe300c80cf2000f80f33
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 21673033217
noncomputable def c1489tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c010cc0433f00ffc03001033c03cf0000c000f00c3c003f0
noncomputable def c1489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf343f0d0c3343ccd0c0343c0d0030403c103f04330d
noncomputable def c1489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1489tll c1489tlr
noncomputable def c1489trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf2330c8c33203f343fcd300c8cf32
noncomputable def c1489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f33
noncomputable def c1489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1489trl c1489trr
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1489t⟩
theorem c1489tll_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tll.values = true := by
  decide +kernel
theorem c1489tlr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tlr.values = true := by
  decide +kernel
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1489tll c1489tlr (by decide +kernel) c1489tll_closed c1489tlr_closed
theorem c1489trl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489trl.values = true := by
  decide +kernel
theorem c1489trr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489trr.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1489trl c1489trr (by decide +kernel) c1489trl_closed c1489trr_closed
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 22953033217
noncomputable def c1490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10fc073f01003043301cc0043c01cf0073301
noncomputable def c1490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1490tlll c1490tllr
noncomputable def c1490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d03f043fc1cff0433c1033043cc1cf30733c1
noncomputable def c1490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdcc3343ccdcf3373f0d0cc37330d0fc3430cd
noncomputable def c1490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c1490tlrl c1490tlrr
noncomputable def c1490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1490tll c1490tlr
noncomputable def c1490trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc8c032330c8c33233f343fcd0cf3733cd03f373fcd
noncomputable def c1490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e300f80c3e330f8cff2033c8ccf230fc8003e
noncomputable def c1490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1490trll c1490trlr
noncomputable def c1490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe00ff8c3fe03ff80cfe03cf8cf3e303f8ccfe
noncomputable def c1490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc0c3f0fccf3f33300fccc3f
noncomputable def c1490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1490trrl c1490trrr
noncomputable def c1490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1490trl c1490trr
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1490t⟩
theorem c1490tlll_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlll.values = true := by
  decide +kernel
theorem c1490tllr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tllr.values = true := by
  decide +kernel
theorem c1490tll_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1490tlll c1490tllr (by decide +kernel) c1490tlll_closed c1490tllr_closed
theorem c1490tlrl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlrl.values = true := by
  decide +kernel
theorem c1490tlrr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlrr.values = true := by
  decide +kernel
theorem c1490tlr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c1490tlrl c1490tlrr (by decide +kernel) c1490tlrl_closed c1490tlrr_closed
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1490tll c1490tlr (by decide +kernel) c1490tll_closed c1490tlr_closed
theorem c1490trll_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trll.values = true := by
  decide +kernel
theorem c1490trlr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trlr.values = true := by
  decide +kernel
theorem c1490trl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1490trll c1490trlr (by decide +kernel) c1490trll_closed c1490trlr_closed
theorem c1490trrl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trrl.values = true := by
  decide +kernel
theorem c1490trrr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trrr.values = true := by
  decide +kernel
theorem c1490trr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1490trrl c1490trrr (by decide +kernel) c1490trrl_closed c1490trrr_closed
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1490trl c1490trr (by decide +kernel) c1490trl_closed c1490trr_closed
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 24233033217
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f00ff80f33033c803cd300c8003e0c33400c103f0403f0000c030f00c0043ccd
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 25513033217
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd0cf340fc10c3343ccd03fc03001000c030f000fc000c1
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33033cc033f000f803fe300c80cf200fc80ffe
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1257033217
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc003e03ccc0cf30030403cd000c030f00c004c032
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1321049297
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec03c3fdcff703230040c100c0cf033330c1
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 9001049297
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff703200f8c0100c0cf033300c1
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 15401049297
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fc3fdcff703230040c100c0cf033330c1
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 16681049297
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f00f803fc0c83fdcff4c320304ccc30040cc00c0cf0c3330c1
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 20521049297
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff703200f8c0100c0cf033300c1
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 21801049297
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ec0ff0320ff73fd00f80c1c304ccc00c0cf03004cc1
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 23081049297
noncomputable def c1500tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b983b5d5401160eb6130045f7ad84c22e6005755000276adb2c00000000600045800779000015ab5e4004c800743c
noncomputable def c1500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058e01160ad66d4045f6b59b522c80000e0800055af20100080ab619004580002010000000c80400200efcad
noncomputable def c1500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599676116308) c1500tll c1500tlr
noncomputable def c1500trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9940000a9f22e60075ba88b983bd6ea22e7def5ba8045f7b56c200095ab56f800202b56c201160ed5b0800276b56da
noncomputable def c1500trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x173d77bded75cf40003b5d73d001ded75cf40ef7b5c8b803bdab7012c0ed6adc04b77b5ab722e00076adc8b877bdab7
noncomputable def c1500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19327441591) c1500trl c1500trr
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20535400098) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1def41de801def6a0ed7b5a82b5002b5ab40038000), (unpackWindows 5 3 5 0x9922e6022c0020000), c1500t⟩
theorem c1500tll_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tll.values = true := by
  decide +kernel
theorem c1500tlr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tlr.values = true := by
  decide +kernel
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599676116308) c1500tll c1500tlr (by decide +kernel) c1500tll_closed c1500tlr_closed
theorem c1500trl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500trl.values = true := by
  decide +kernel
theorem c1500trr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500trr.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19327441591) c1500trl c1500trr (by decide +kernel) c1500trl_closed c1500trr_closed
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20535400098) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 7721049397
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc043f010c00433cc0ff303c010c33033f00ffc030f0000c00c300f3c03ccc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f000f8c3f233fc80c3e303c8c33233cc8c03200ff40ffd330c8ccf2
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1502M : Machine 4 := unpackMachine4 10281049397
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0ffc0fff00cfc03cf03f3c0f3f00c3c0ff30003c0fc30000c0f0303ccc0f0f0
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc043f010c0043fcc3ff303c010cf303ccc3f33030cc3cc30ff0c3c330f3cc
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc332030c8cc320fff433fd03ff4c0320f3f43f3d0c3f43c3d00f04303d0ccf403fd
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c3f0f00c3c300f0f03c330f003f8003e030f8c3f2303c8ccf233fc80cfe
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 23081049397
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0ffc0fff00cfc0fcf000fc0f3f03c3c0ff300c3c0fc30000c0f0303ccc03cf0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10cc043f010c0043fcc3ff303c010cf303ccc3f33030cc3cc30ff0c3c330f3cc
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f230cc8cf32300c80ffd0fff4cc3200ff430fd0f3f4333d0c0f43c3d0fcf433fd
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ccfc0f3f0f0fc0ffe0c0fc033f033f80c3e003f8cff2333c8c3f2000f803fe
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 1321049497
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3f0c010307cf000c303033c0cfc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0c803ec0f8ffdf3043fdcff7ffd
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 3881049497
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef03fffd0ff4ffdc0cbcfc3007cf000c0cf033f00c1
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 10281049497
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc3ef0fb0323ff7ffd00f80c13007c0133f003033c3cf0f3f03fd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 15401049497
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3ffff43fd3ff7032f007cfc3007cf000c0cf033f00c1
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 16681049497
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3fc0c8ffdfff7c320307cfc3007cf000c0cf033f03fd
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 20521049497
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff703200f8c0100c0cf033f00c1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 23081049597
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c13ff3ffc3007c3c33f0cf000c3c300fc3cfc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc0fe0ff8cffc0c83f233f43fd3ff403e
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 1321065297
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30040c1c304ccc00c0cf0f3c3ccc
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f8cfef3fb032cff4ffdfff7c32
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14121065297
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdf0040c1c304cccf330cf000c0c30f3c0c01
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0fc03e30f8cfefff70320ff73fd3ff7c32
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1321065397
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d3f07fc10f040c1c3073c1f333cf033330f000c00f033c0c01
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff3fb0fe33f830f00fb032f0c8ffd0ff73fdfff40fe
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 2601065397
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff40c1c307c3d3333ccc00c0cf0f3c0c01
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f00f8cfefff7032f0cbcfe
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3881065397
noncomputable def c1515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01ffc0cccf3303f000c0cf0f3c0ff0
noncomputable def c1515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7c3d03043c130f4cfd
noncomputable def c1515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1515tll c1515tlr
noncomputable def c1515trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fb3f200fb0f2c0cbc3203c83f2
noncomputable def c1515trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffe33fbcfe0ffbffe
noncomputable def c1515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1515trl c1515trr
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tll_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tll.values = true := by
  decide +kernel
theorem c1515tlr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tlr.values = true := by
  decide +kernel
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1515tll c1515tlr (by decide +kernel) c1515tll_closed c1515tlr_closed
theorem c1515trl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trl.values = true := by
  decide +kernel
theorem c1515trr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trr.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1515trl c1515trr (by decide +kernel) c1515trl_closed c1515trr_closed
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 10281065397
noncomputable def c1516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3001fc007f3f03c333f0ccfc3c033f0000c030f03c3c0f3f0
noncomputable def c1516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f0fd00ff433fd3c0f7f03d3cc07f30100304f0fd
noncomputable def c1516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1516tll c1516tlr
noncomputable def c1516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e030f8c0f2f03c8003e300cbc0320fff4fffdffff7f032
noncomputable def c1516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf3fefcff8330f3c3fbf0fe3f0fbfc3e0c3f833fe
noncomputable def c1516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1516trl c1516trr
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1516t⟩
theorem c1516tll_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tll.values = true := by
  decide +kernel
theorem c1516tlr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tlr.values = true := by
  decide +kernel
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1516tll c1516tlr (by decide +kernel) c1516tll_closed c1516tlr_closed
theorem c1516trl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516trl.values = true := by
  decide +kernel
theorem c1516trr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516trr.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1516trl c1516trr (by decide +kernel) c1516trl_closed c1516trr_closed
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 14121065397
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3f833f3cfc03efff7032f0c8cfe
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 15401065397
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f43fdc304cc1f307ccc3007cf000c0cf033300c1
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3f833fccfc03ec0fb0323ff7ffdf0c8cfe
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21801065397
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f007fcc3004f01f333ff03333cf000c0cf03fc0fcc
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdfcf40fd33f4c3df0f4fc13307cc1ff04f3d
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e00fb3f2ffcb03ec3cb332fccb0323ff7ffdf0cbcf2
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ffbffeccfccfef3fbf3eccf8f3ec3fb3fe
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 23081065397
noncomputable def c1520tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x272950073529429f2400074992729b0001d2640045401cd4a52729b0001cf100000000000c0000004a3443000042400073c4047c90001d264
noncomputable def c1520tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x11f240000647400000000c40100002344310040109000004019ca86344d4a5042594a345c9c29b6528d17272729b00000401
noncomputable def c1520tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1243612402324) c1520tlll c1520tllr
noncomputable def c1520tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x966700734a499ca6cd4a3651496670001ca496d99c00072926729b1d28d9459ca6c0000647400040073df250042474a3651401093528d945
noncomputable def c1520tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1091000001c0801150074a58d9ca5401d2963672a18d17255d2599e344d2925b6678d134a4900486345c957599ca0073df6d
noncomputable def c1520tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482028482153033) c1520tlrl c1520tlrr
noncomputable def c1520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184481730271517) c1520tll c1520tlr
noncomputable def c1520trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b6671d28d12a6672800006c78000445c5e1262599c74a344a800044a34490e7c96400001c08a6d900000702000100000243800003528d112
noncomputable def c1520trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x66729171785b845650001cd4a2959400073528011f0001c93e6d99cd4a344a999ca0001db366672928d16cda729f0001c93e
noncomputable def c1520trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165370017665322) c1520trll c1520trlr
noncomputable def c1520trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa6d944d4a78e1096473529e38a6d91cd4a78e1096513529e3842590074a78e2a19528d135c800041d28d57e6672874a355f8a6d90074a78e
noncomputable def c1520trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6672913528e1d99ca0074a36f0001113528e1c01098d1717679ca7c01d28c9c00041cd4a3576672873528d5e729b8d171767
noncomputable def c1520trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1232663257895) c1520trrl c1520trrr
noncomputable def c1520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79599873838450) c1520trl c1520trr
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183360743802626) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xd4a31d28e345c44d4873520074928d18d13401cd0001c0000), (unpackWindows 17 3 6 0x1b6672599e72a100486729f0047e729b29b6442599ca54011566728a7c911f240109000100000), c1520t⟩
theorem c1520tlll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlll.values = true := by
  decide +kernel
theorem c1520tllr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tllr.values = true := by
  decide +kernel
theorem c1520tll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1243612402324) c1520tlll c1520tllr (by decide +kernel) c1520tlll_closed c1520tllr_closed
theorem c1520tlrl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlrl.values = true := by
  decide +kernel
theorem c1520tlrr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlrr.values = true := by
  decide +kernel
theorem c1520tlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482028482153033) c1520tlrl c1520tlrr (by decide +kernel) c1520tlrl_closed c1520tlrr_closed
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184481730271517) c1520tll c1520tlr (by decide +kernel) c1520tll_closed c1520tlr_closed
theorem c1520trll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trll.values = true := by
  decide +kernel
theorem c1520trlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trlr.values = true := by
  decide +kernel
theorem c1520trl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165370017665322) c1520trll c1520trlr (by decide +kernel) c1520trll_closed c1520trlr_closed
theorem c1520trrl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trrl.values = true := by
  decide +kernel
theorem c1520trrr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trrr.values = true := by
  decide +kernel
theorem c1520trr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1232663257895) c1520trrl c1520trrr (by decide +kernel) c1520trrl_closed c1520trrr_closed
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79599873838450) c1520trl c1520trr (by decide +kernel) c1520trl_closed c1520trr_closed
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183360743802626) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 1321065497
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304c0103070c1f3c0cfc00c303033c3cfc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03c03ec0f8cfefff70320ff73fd3ff7c32
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14121065497
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4c01f0040c1f3c0cfc00c3c3033c3cfc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbcfec0cbc320ff4ffdfff403e
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 2601065597
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff7c3d03070c103f7cfc3007cf000c0cf033f3c01
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3f83cfcf3c03e30fb0323ff7ffdf0c8cfe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 3881065597
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc304c3df0f7cfc3007cf000c0cf033f00c1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3f83cfcf3c0fec3fbc32fff703200f8cfe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14121065597
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc03efff7032f0c8cfe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 15401065597
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c010307c3d33f3cfc00c0cf0f3c0c01
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83fff0c803e3ff7ffdc0cbc3e
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16681065597
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc03efff7032f0c8cfe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 21801065597
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f43c130f4cfdf007cfc3007cf000c0cf033f00c1
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffff83fe3ff83ff33fbc3e03fbc32fff703200fbcfe
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 23081065597
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd30f40c10f07c3d3004cfcf3f3cf000c0cf00fc3c01
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ffbcfe0ffbffe03f803ef0fbc32fff70320fc8cfe
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 1321073237
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e333c3fdcff703230040c100c0cf0c0330c1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 1321073337
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c304cf000c303030c300c
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e303f032c3f43fdcff403e
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 1321073357
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf0c0300c1
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 1321073437
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c304cf000c303030c303c
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e303f032c3f43fdcff403e
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 1321073457
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e333c3fdcff703230040c100c0cf0c0f30c1
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 1321073477
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1c0f00fc00c0cf0f3c30fc
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00f8c3e333f032cff4ffdfff4c32
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 1321073537
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf0c0f00c1
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1321073557
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e333f0320ff73fd00f80c1c30703c00c0cf03004cc1
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 1321073577
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fc0cff3c03cf03f003fccc3c00ff0000c3c0300c3c0c03c
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4f0c103f0430fd0c0073001f3ff03ffccfff000c1
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff23ffcb30f23c3c8f3f2cfff4c0320cff733fd0fff430f2
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3f30cf3c33cf3cff3ff8f00ff00f803fe03ff830cf
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 2665073217
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfc0f8c03c0c83fdcff403e33040c1c304cf000c3030300703d
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 3305073217
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f7fc1c0f73c1c3043c13f04c01f3c3001c3c0030f0c00f033c00c1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30cc0fec3fbc33c0cbffd00cb3fdf3f43fd3ff403e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 3881073217
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e333f3fdc0c803e03070c100c0cf030043fd
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 5225073217
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccfc0c803e000f0c10ff4c0100c0cf003073fd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 5545073217
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf000f00f00fb3fdc0cb03e33040c1c304cf000c303030043fd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 5673073217
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdff04c3dcf070c10f04fc1f007cf030070f000c00f033c00c1
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00f0fe000f00ff0f803e30f80323ff7ffdc0c80fe
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 5865073217
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3033c00c1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00f303c033cff703200fb033
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 7721073257
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf00c300c1
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 7721073277
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c03fe3c03c00f200ff4c032000f80fc10c00400c10c03000300c3c003f000c3030fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 7721073337
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403fd0cc0430010f0043f0100c3033f00ffc030f0000c00c300f3c00f0c
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c003e030f83ccf30fc8c0f2333c8c332300c8cc3233cc8cff2
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 7721073437
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf00cf00c1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 7721073457
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8ccfc0c83fdcff403ec304c01030433c00c0cf0ccf0cc1
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 7721073557
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100cf0c33c000c030f0cc3c03001
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c033e30cf830cf300c8003ecf30403fd30ff4c03e
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 9833073217
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d030433d3cf4c0100c0cf0f3c3c01
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333c03e3ff7ffdc0cbc3e
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 10281073217
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8ccfc0fb03200f833e0ff70c13304c0100c0cf003073fd
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 11625073217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc1cf30730c10030430c10330730f00c004c330000c003300c3c33001
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33c030f0f00f3c0330c3c033e30cf8003e30ff4c032300f80c03
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 11945073217
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8cc3200ff43f01003040ffd0f0043ff00c0043cf0000c030f00cfc03301
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c030f03c3c3ccf030f8cff2000f8ccf233cc8c0f230fc80c03
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 12073073217
noncomputable def c1556tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00f3c33cf03f3c330f0000c000f00c3c0f0f0
noncomputable def c1556tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00730013c004fff03cfc03ff0cffc03001
noncomputable def c1556tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1556tllll c1556tlllr
noncomputable def c1556tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cfc04ff0100304f3013f0043301ccc043f01
noncomputable def c1556tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f73fc13ff0733c1cf304fcc100f04f3c1
noncomputable def c1556tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1556tllrl c1556tllrr
noncomputable def c1556tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c1556tlll c1556tllr
noncomputable def c1556tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fdcfcf730fdcf3f7333d0f0f73c3d0ccf43f3d
noncomputable def c1556tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff7cffd0fff40ffdf0ff433fdccff4cffd
noncomputable def c1556tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1556tlrll c1556tlrlr
noncomputable def c1556tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2f0cc8cf32f3ccbcc32300cbc032330c8c332
noncomputable def c1556tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fbcff2000fbc3f2333cbccf230fc8cff2
noncomputable def c1556tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1556tlrrl c1556tlrrr
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1556tlrl c1556tlrr
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1556tll c1556tlr
noncomputable def c1556trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33e0f0fb3c3e30cf8cc3e0c0fb303e030fbcc3e
noncomputable def c1556trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f800fe303f83f3ecccf8cf3ef3cfb3f3e
noncomputable def c1556trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1556trlll c1556trllr
noncomputable def c1556trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003f3ff800030c00fc3fe333fbccfe30ff8cffe
noncomputable def c1556trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30cff033c30cfc030300c3c03cf00cf303
noncomputable def c1556trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1556trlrl c1556trlrr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1556trll c1556trlr
noncomputable def c1556trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0fcc03cf00f0303fc00f3ff0c000f3003c300f
noncomputable def c1556trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3fc30f0cc3c030f0f03f3c0f3f03cc30f
noncomputable def c1556trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c1556trrll c1556trrlr
noncomputable def c1556trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf3fc3c30cfcc33c3f0f03c3ccf0ff3c3f3f0f
noncomputable def c1556trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3c3fcfcff3f33cfcf33cfccf0cf3cf3cf
noncomputable def c1556trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15567) c1556trrrl c1556trrrr
noncomputable def c1556trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62223) c1556trrl c1556trrr
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30fc300), c1556t⟩
theorem c1556tllll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllll.values = true := by
  decide +kernel
theorem c1556tlllr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlllr.values = true := by
  decide +kernel
theorem c1556tlll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1556tllll c1556tlllr (by decide +kernel) c1556tllll_closed c1556tlllr_closed
theorem c1556tllrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllrl.values = true := by
  decide +kernel
theorem c1556tllrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllrr.values = true := by
  decide +kernel
theorem c1556tllr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1556tllrl c1556tllrr (by decide +kernel) c1556tllrl_closed c1556tllrr_closed
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c1556tlll c1556tllr (by decide +kernel) c1556tlll_closed c1556tllr_closed
theorem c1556tlrll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrll.values = true := by
  decide +kernel
theorem c1556tlrlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrlr.values = true := by
  decide +kernel
theorem c1556tlrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1556tlrll c1556tlrlr (by decide +kernel) c1556tlrll_closed c1556tlrlr_closed
theorem c1556tlrrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrrl.values = true := by
  decide +kernel
theorem c1556tlrrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrrr.values = true := by
  decide +kernel
theorem c1556tlrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1556tlrrl c1556tlrrr (by decide +kernel) c1556tlrrl_closed c1556tlrrr_closed
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1556tlrl c1556tlrr (by decide +kernel) c1556tlrl_closed c1556tlrr_closed
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trlll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlll.values = true := by
  decide +kernel
theorem c1556trllr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trllr.values = true := by
  decide +kernel
theorem c1556trll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1556trlll c1556trllr (by decide +kernel) c1556trlll_closed c1556trllr_closed
theorem c1556trlrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlrl.values = true := by
  decide +kernel
theorem c1556trlrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlrr.values = true := by
  decide +kernel
theorem c1556trlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1556trlrl c1556trlrr (by decide +kernel) c1556trlrl_closed c1556trlrr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1556trll c1556trlr (by decide +kernel) c1556trll_closed c1556trlr_closed
theorem c1556trrll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrll.values = true := by
  decide +kernel
theorem c1556trrlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrlr.values = true := by
  decide +kernel
theorem c1556trrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c1556trrll c1556trrlr (by decide +kernel) c1556trrll_closed c1556trrlr_closed
theorem c1556trrrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrrl.values = true := by
  decide +kernel
theorem c1556trrrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrrr.values = true := by
  decide +kernel
theorem c1556trrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15567) c1556trrrl c1556trrrr (by decide +kernel) c1556trrrl_closed c1556trrrr_closed
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62223) c1556trrl c1556trrr (by decide +kernel) c1556trrl_closed c1556trrr_closed
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 12265073217
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0043cf00cfc03ff00ccc03f30000c030300f0c030f0
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc80ffd300c8cc32003f40cfd0cc043f010030403fd
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0033030cc000f33fc8003e303c8ccf230fc80c3e
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0c33c3ccf0cf3c0f0f0f03c030f0cc3c3f0f
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 12713073217
noncomputable def c1558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc10c3f43f010f00433010030433f00ffc03cf0000c030f000fc03001
noncomputable def c1558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c8c3f233cc800f2303c8c032330c80ffd00ff433fd0fff4c332
noncomputable def c1558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1558tll c1558tlr
noncomputable def c1558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0f00c3c0c0f0c03cf00f0f03c0033030cc03fe000f80c3e03ff8000f
noncomputable def c1558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3cffcf3f33c33cf3cf3c30cf3c33c3f0f3cc3c0f0f3fc3c3ccf
noncomputable def c1558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c1558trl c1558trr
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1558t⟩
theorem c1558tll_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tll.values = true := by
  decide +kernel
theorem c1558tlr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tlr.values = true := by
  decide +kernel
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1558tll c1558tlr (by decide +kernel) c1558tll_closed c1558tlr_closed
theorem c1558trl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558trl.values = true := by
  decide +kernel
theorem c1558trr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558trr.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c1558trl c1558trr (by decide +kernel) c1558trl_closed c1558trr_closed
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 14121073237
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c307cf000c303033c3c0c
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00fb03e33ffffd0ff73fd3ff7032
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 14121073277
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0323ff7ffd00f8c010307cf000c0cf0f0303fd
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 14121073337
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e33fc0c10ff70323033c0c00c0cf00030c01
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 14121073377
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc03efff703230f83fdf0040c1f03003033c3cf03004ffd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14121073397
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30040c133f7cf000c3c3033c3c0c
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc03e3ff7ffdc0c8c3f
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 14121073437
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c010307cf000c3c3033c3c3c
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff403e
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 14121073457
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0c8ffdfff403e0304c01f007cf000c0cf0f0f03fd
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 14121073477
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0c01f007c3c00c0cf0f3c0cfc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33ffc323ff7ffdc0c803e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 14121073537
noncomputable def c1567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fcfc0f030fc3c3f00ff0000c3f0300c3c0f03c
noncomputable def c1567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc004fffcffff00ffc0cff0f3fcfcff03ffc
noncomputable def c1567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1567tll c1567tlr
noncomputable def c1567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c833fd0fff7f0fd03f0430fd3c3f403fd
noncomputable def c1567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffff03f00ff80ffe3c0fc30ff
noncomputable def c1567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1567trl c1567trr
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1567t⟩
theorem c1567tll_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tll.values = true := by
  decide +kernel
theorem c1567tlr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tlr.values = true := by
  decide +kernel
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1567tll c1567tlr (by decide +kernel) c1567tll_closed c1567tlr_closed
theorem c1567trl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trl.values = true := by
  decide +kernel
theorem c1567trr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trr.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1567trl c1567trr (by decide +kernel) c1567trl_closed c1567trr_closed
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 14121073557
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c010307cf000c3c3033c3c3c
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff403e
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 14121073597
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff703200f8c0100c0cf0f0f00c1
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 15465073217
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1f3c0c0100c303033c00c1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0fbc0333ff032cff4ffdfff403e
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 16105073217
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f7cf000c3c3033c0c01
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ff0320ff4ffdfff403e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 16681073217
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff00fbffdc0cbc3e0ff7c010307cf000c0cf03004ffd
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 18025073217
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70c13307cc1f3c0c0100c303033c00c1
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fc03e3ff7ffdc0cb03e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 18665073217
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7cf000c3c3033c0c01
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc03e3ff7ffdc0cbc33
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 20521073237
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e33fc0c10ff703203303cc00c0cf00030c01
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 20521073297
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0430010030430cc000c030f000fc003cc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf03f003fc03fe00ff4c032000f8c03f
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 20521073437
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc3007cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc03ef0fccff3ff7ffd33f7cfd0ff7032
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 20521073497
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff703200f8c0100c0cf00ff00c1
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 20521073537
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0430fd0fff030010030403fc0cff00ff0000c030f00c3f00ffc
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf03f0c3fcf0ff000f803fe0cff43ffd300c80ffe
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 20521073557
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc30ff000f803fd300c803fe03f0430010030430fc000c030f000ff030fd
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 2) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 20521073577
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f403fd0c00400c103f0403fc0cff00ff0000c030f00c3f03ffc
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf03f0c3fcf0ff000f803fe0fff4c03203fc80ffe
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 21801073217
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff03200f80c100c0cf030043fd
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 23145073217
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f7cc1f0f7cfdc304c010304cf000c3030f3c0cc1
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cffefffbc3f0ff8cfef3f803efff7032c0fb3fe
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 23337073217
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff40c1c307cf000c0cf03007c3d
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03000f003f0ff3fe3ffbcfe00f8cfe0ffbffe
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 23657073217
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff40c130f7cf000c0cf03007c3d
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fc3fe3ff8cfe00f80fef3fbffe
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 23785073217
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf3c0c0100c3c3033c00c1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef0cfc3ff3f83fec0c803e33f8ffe
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 24297073217
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd30040c100c0cf0f3c3c3d
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffe00f8cfef3fbffe
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 24873073217
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f43f3d3ff0403c13cf04303d3c0040cf00c00730f0000c030f03c3c000c1
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f83f3e000fbc03203cc8303ecfff433fdccff403fdcc3f73cfdf0ff4c032
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff30ff3c0fc0fc33ff0cff3f3c00fc3fef3ff80cfe003fbc0fef33f8f3c3
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fff3ffffcfff3cffc0fff0ffffc3ff0cffcfcff0f3ff3cff00fff33ff
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 25193073217
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff83ffe3fff4c032000f8f0fd00ff43001000c030f000304f3fd
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 25385073217
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8003e00ff433fd0fff400c103f040ff0000c030f00c00430fd
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff03ff80ff33c0fc03ff
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 25513073217
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff70320ff7c3d33f4ffd0f04c010307cf000c0cf00fc0c3d
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3fef0cccfe00f80fef3f83f3
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 1321089297
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9693f2f6210000000c8040003f2f20101160000805969000743cb49077e5fa11a58000201b49877c6cb00001df9790000877c6cb004580077900000000060248a00001804696001de40969000743c
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12c03be51e4cb00ef947b49877e56fa48d000058e000877e56fad240000a1fd2c80000e0a4c580ef8e522c80000e0ad240003d51000803bf2b648d00efcad011603be394002000058e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1746238895649) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bf203bc0038000), (unpackWindows 11 3 5 0x1246a4cb009665a44b4ad26234b011769200020000), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1746238895649) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 105089397
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c0103043f000c00f033c00cc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ffb03233f43fd3ff403e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 169089397
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040cc00c0cf00fc03cc
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ffb03233f43fd3ff403e
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 233089397
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040cc00c0cf00fc03cc
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30300f80fe0ff80f20ff4ffdc0c83f2
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 425089397
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff0003300c33c03f000c303030c33f0
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43c1cf04fc103070c1cf30c013c04cc1
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cff4ffdc3f4cfd0ff7032
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 489089397
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f43c1cf04fc103070c1c004c013c04cc1
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb0320ccb332cff4ffd3cf4cfd0ff4032
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3fe0c0f30303fb0fec0f833eccf83fe
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 553089397
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb332c3cb3f200cb0320ff73fd3ff4c32
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cff8303cc0f0fe0cfb33e03f83fe
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1599M : Machine 4 := unpackMachine4 617089397
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd0c3f43cfd003043c010fc040fc103f303ff000f303cf0000c030f003fc03001
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0f0303ff80c3e00ff8000333fc8cf3230fc8c03203ff43ffd330c8003e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 745089397
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c010304ff000c0cf00fc00cc
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0fe0ffb03233f43fd3ff403e
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 873089397
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040cc00c0cf00fc03cc
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f80fe0ff8cf20ff4ffdc0c8ff2
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 1065089397
noncomputable def c1602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f070c13004f010304cc1
noncomputable def c1602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1602tll c1602tlr
noncomputable def c1602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecccb0f2cfc8ffd33f43fdcff7032
noncomputable def c1602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1602trl c1602trr
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602tll_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tll.values = true := by
  decide +kernel
theorem c1602tlr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tlr.values = true := by
  decide +kernel
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1602tll c1602tlr (by decide +kernel) c1602tll_closed c1602tlr_closed
theorem c1602trl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602trl.values = true := by
  decide +kernel
theorem c1602trr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602trr.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1602trl c1602trr (by decide +kernel) c1602trl_closed c1602trr_closed
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 1129089397
noncomputable def c1603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070cc0f333cccfc0ff000c0cf00fc00cc
noncomputable def c1603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f04c3d3cf43c103070c133073c1
noncomputable def c1603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1603tll c1603tlr
noncomputable def c1603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecccb0f2cfc8ffd33f43fdcff7032
noncomputable def c1603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1603trl c1603trr
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1603t⟩
theorem c1603tll_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tll.values = true := by
  decide +kernel
theorem c1603tlr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tlr.values = true := by
  decide +kernel
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1603tll c1603tlr (by decide +kernel) c1603tll_closed c1603tlr_closed
theorem c1603trl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603trl.values = true := by
  decide +kernel
theorem c1603trr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603trr.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1603trl c1603trr (by decide +kernel) c1603trl_closed c1603trr_closed
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 1193089397
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070cc0f333cccfc0ff000c0cf00fc00cc
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f04c3d3cf43c103070c133073c1
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1604tll c1604tlr
noncomputable def c1604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3c8cf2cfcb332cff4ffdc0c80f2
noncomputable def c1604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1604trl c1604trr
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604trl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trl.values = true := by
  decide +kernel
theorem c1604trr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trr.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1604trl c1604trr (by decide +kernel) c1604trl_closed c1604trr_closed
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 1257089397
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f400c103f0430fd00f300fcc000c030f003fc03001
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f3000f803fe0cff43ffd300c80ffe
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 1321089497
noncomputable def c1606tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1324b76ddc8bc9397b772004be5eddc8926477e52f249900074bc25e4001d2f1324e5eddc8000877c6eb0000376d790000077e5e4004580077900000000060249a00001804f16001de400023771bac
noncomputable def c1606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9264fcbda949793f2f6a50001b6bc8053c580002010000000c8040003f2f201bc9277e5fc0979376d4ec4c9277e5fc097965ed4ec012eddb772249965ed4ec9264ddb53b00458000201
noncomputable def c1606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239671422408) c1606tll c1606tlr
noncomputable def c1606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000058e22c80000e0b8b200003820009b6edb76f248003e510008f6edb7404580ef8e50117b6ee2d649e00efcad0116f6ee2d49796dbb6a525e4f6eda964996dbb6a5000803bf2b53248003e51
noncomputable def c1606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12fb6ee51d32480ef967012e03be51d324edbb937bc93b6ee4dc04bbdbb9474c92f6ee4dd324bf2f937bc92fcbe4dd3248000a1f0008ddb56f80021df95bebc92000287ef24bdbb937
noncomputable def c1606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2516313965966) c1606trl c1606trr
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515036518053) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6dbb7b7677e5f9780ef6edb97b40038000), (unpackWindows 10 3 5 0x249e009725e524c93c5808bbc9299240020000), c1606t⟩
theorem c1606tll_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tll.values = true := by
  decide +kernel
theorem c1606tlr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tlr.values = true := by
  decide +kernel
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239671422408) c1606tll c1606tlr (by decide +kernel) c1606tll_closed c1606tlr_closed
theorem c1606trl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606trl.values = true := by
  decide +kernel
theorem c1606trr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606trr.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2516313965966) c1606trl c1606trr (by decide +kernel) c1606trl_closed c1606trr_closed
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515036518053) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 105089597
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03233f43fd3ff403e
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 169089597
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040fc00c0cf00fc03fc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03233f43fd3ff403e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 233089597
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03233f43fd3ff403e
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 425089597
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fc3fc033cccf0cf00fc333000c03303cc33f0
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43c1cf04fc103070c1cff0c013c04cc1
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cff4ffdc3f4cfd0ff7032
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 489089597
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f430103043c103f03fc00c0cf00fc0c01
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f80fe0ff80f20ff4ffdc0c83f2
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 553089597
noncomputable def c1612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ff003f30fc33c03f000c00f0c3c33f0
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1612tll c1612tlr
noncomputable def c1612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8f32c3cb3f2c0c83320ff73fd3ff7332
noncomputable def c1612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c1612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1612trl c1612trr
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1612t⟩
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tll.values = true := by
  decide +kernel
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tlr.values = true := by
  decide +kernel
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612trl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612trl.values = true := by
  decide +kernel
theorem c1612trr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612trr.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1612trl c1612trr (by decide +kernel) c1612trl_closed c1612trr_closed
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 617089597
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd0c3f43cfd003043c010fc040fc103ff03ff000ff03cf0000c030f003fc03001
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f0303ff80c3e00ff8000333fc8cf3230fc8c03203ff43ffd330c8003e
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 809089597
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 1065089597
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1129089597
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 1193089597
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040fc00c0cf00fc03fc
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff83f20ff4ffdc0c803e
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 1257089597
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 41105217
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fe00f80fec0c83fd3ff43f230f40c10f043f000c0cf03004cfd
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 105113237
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c0c10ff703203303cc00c0cf00030c01
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 105113597
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fdc0c803e0ff0c0100c0cf003f00c1
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 169113217
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff703200f80c100c0cf030040fd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 7913113217
noncomputable def c1623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc0c013c04f3000c0330ccc0cf0
noncomputable def c1623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f4cfd0ff4f3d3304fc130f40fd
noncomputable def c1623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1623tll c1623tlr
noncomputable def c1623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c30ffb3fe0f0cfc3
noncomputable def c1623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1623trl c1623trr
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1623t⟩
theorem c1623tll_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tll.values = true := by
  decide +kernel
theorem c1623tlr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tlr.values = true := by
  decide +kernel
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1623tll c1623tlr (by decide +kernel) c1623tll_closed c1623tlr_closed
theorem c1623trl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trl.values = true := by
  decide +kernel
theorem c1623trr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trr.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1623trl c1623trr (by decide +kernel) c1623trl_closed c1623trr_closed
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 10473113217
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd0f3f4303d0ccf43f3d0c00400c1000c030f0033c003c1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf00f3c03fe03f0c00cf000f800fe300c8033203cc80cfe
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 20713113217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff703200f83fe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 23273113217
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fec0c83f200f83fe
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 7977113217
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc0c013c04f3000c0330ccc0cf0
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4f3d3304fc130f40fd
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb0f23ff7032cccb3f2
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 10537113217
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4303d0ccf43f3d0c00400c1000c030f0033c003c1
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf03f0c00cf0333c00fe00cc80f32000f80cfe
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 16937113217
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200f8ffdf3f43fdfff7c010307cf000c0cf03007c3d
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0f0fcfef0f8cfe3ff80ff
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 20777113217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff703200f83fe
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 23337113217
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fec0c83f200f83fe
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 2985113217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x91d36ab578980074b55e2da8ea29578b00078a55e2c78ea29400200edaad0000000c804045ea3a6e00116000080404580076900000000060000036ae180011678e9b8000055c3201
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f003c756c8bc4751d5b22f003a6d3c0001db57130001a6d5c4c8bc4749b4f22f003b6758002000058e0008dab9638045e9b5c395e27a8e92d40459db5c3922c80000e088bc474d9d6
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617489536181) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8e8f1d69b53b6b1d44078b6ae8e9a03b40038000), (unpackWindows 4 3 5 0x22f0022c0020000), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617489536181) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 4265113217
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1177f75da40459db7d41d63003b6f3400200edbad0001780c8075898000a9d5ea6001d2d7189800020172f4dbfbb800458000201c626001da4000000001800000dbc0600045800769022f4dbfbb800000003201
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5eb076dfd8dcbd00e9c4f5eb0005713c0001db781322dcdbf97d9cb736fe5f622f403a713c8bd00ed9de5eb0001e69b58c00009d6000800016396e59db7d7922c80000e0b13200003820008dbc1639cbd00ed9de
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573534947177) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1b7f1db76de003b40038000), (unpackWindows 11 3 5 0xe5e88bd2f58d6318c4dcb7116e5b96022c0020000), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573534947177) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 5545113217
noncomputable def c1634tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x43400001005035e3db4a1707223400073de1e716000221600000000000c0000003db483000043400073c40435e3db4a170
noncomputable def c1634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x35e7002218964010d1cf6de493503473db7925e7220073db3500001b4831005c88d00001e210001001cf6cd4d7950001cb3d
noncomputable def c1634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c1634tll c1634tlr
noncomputable def c1634trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x79c8800083618435e0073d56e40d7801cf55b8000400000d0e35035b4a141e443440000070288d7800001c0800043db48d0e
noncomputable def c1634trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x35e7073db4a2c435e0072dc5740d7801cb715de7160000181f40d40f6d23619c598000008030000073db484cd79c0001d62f
noncomputable def c1634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74011911687558) c1634trl c1634trr
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1157177561209) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1cf6cf6d20073c00080001c0000), (unpackWindows 12 3 6 0x79c89035e10d78d79c79c59035010d41c88d35034010d000100000), c1634t⟩
theorem c1634tll_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tll.values = true := by
  decide +kernel
theorem c1634tlr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tlr.values = true := by
  decide +kernel
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c1634tll c1634tlr (by decide +kernel) c1634tll_closed c1634tlr_closed
theorem c1634trl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trl.values = true := by
  decide +kernel
theorem c1634trr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trr.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74011911687558) c1634trl c1634trr (by decide +kernel) c1634trl_closed c1634trr_closed
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1157177561209) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 8105113217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da2001d2d57689d344b50001370c80400200ed9ad00089a366b4045d1346d801160000804045800769000000000600000366e180011674d1b600000003201
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb00e9a4722ec9a2691c8bb268d8ce000076cdc4c00051b371300080001638002366e58e011676cece4045d1b3b3922c80000e088bb00ed8ce
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608684618933) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x144d0e9a51b33b66d9b934680ed4d1203a40038000), (unpackWindows 4 3 5 0x22ec022c0020000), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608684618933) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 9385113217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fdcc0f730fd0cf0400c1033043fc10cc043ff00c00430f0000c00f300cfc03f01
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3033cc3cf33ff8c0fe30ff80fc3000f8c3f233fc8c03203ff73ffd303c80f3e
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 15785113217
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd00ff433c10ff07303d0c00400c1000c00f300c3c00cc1
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccffe03f0cc0ff03cf8c0fecfff4c032000f8c3fe
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 17065113217
noncomputable def c1638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1570c806f7880002010000000c806f7880076900000000060000036ae1800116001da400458000201
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22c80000e0b17b80edac5ddee03b6b16fb880074b5dde2000267400200edaad5e22001d2d40459db5c39
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3399600834973) c1638tll c1638tlr
noncomputable def c1638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc5f603b635b77b80008ce22f003b635afbb80078a60008000163800236ae58e5e2e001e29b17b80008ce
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbeee76d777efbb8013bc75e2e76d777f77d80e9bc7000076d5c4c8bc00e9bc7c5f603a6f1d78b8013bc7
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3813260843222) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3234647245698) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db56d5c03b40038000), (unpackWindows 11 3 5 0x1bbef17d9178beeebc5f77be2f7bde2022c0020000), c1638t⟩
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  decide +kernel
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3399600834973) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  decide +kernel
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3813260843222) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3234647245698) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 20905113217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd00ff43fc10330433c1cc0f43ff00c00430f0000c00f300cfc000c1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff33ff80fc3303fc0f3e303f8c03203ff73ffd000f8c3fe
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 22185113217
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd00ff433c10ff07303d0c00400c1000c00f300c3c00cc1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccffe03f0cc0ff03cf8c0fecfff4c032000f8c3fe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 8169113217
noncomputable def c1641tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0103043013fc0c01cc04cf00fc333000c03303cc33f0
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd3cf40fdc3f4c3d0cf73c133043c13f0733d
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1641tll c1641tlr
noncomputable def c1641trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf80fe00fb03e0cfb0f20fcb3323ff703203cb3f2
noncomputable def c1641trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c30ffb3fec30f3c3
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1641t⟩
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tll.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tlr.values = true := by
  decide +kernel
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641trl.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641trr.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 10729113217
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff43cfd00ff43f3d0c0f4333d0c3f403c103c0400c103fc000300c3c00cf00c0040fc1
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0333c03cf03f0c03fe03ff800cf003f80ff2000f80f32300c8033200fc80cfe
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 20969113217
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd300430100c0cf00fc00c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff83c303fc03ec0c80f20fc80fe
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 23529113217
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd300430100c0cf00fc00c1
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff83c303fc03ec0c80f20fc80fe
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 3113113217
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf43f3d0c0f4033d0ccf400c100f040cf0000c030f00c004003d
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c00c30330c0fc3000f800fe300c8033203cc80cfe
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 4393113217
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e78c8075898000a9d0000000c8040458000201c626000080400040e320126277f75ba09898007690c626001da400005fcf180000000006000005e071800116001da43189dfdd6e8
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9899db7d79c62676df5e758c7badbcdd63003b6f3404c7badbcdd626dbfabd49899db7d412627d6df5067a9dfdd4b5000803b6eb67a980074b50116dbfaaf404c00edbcd
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18713873053) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x130dbfa75b58c36fe9d6d630000275a7ac00079a69eb17f7669804c36f09d600097f3d638002000058e0009781d63b1320000382c627d6df5e48b200003820000dbc0e0800036fe792
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275b7f639eb1d6dfd8c0021db7f639eb0005713e7ac5fd5c4f9eb076dfd8c0025fd5c2fc4f403a713c0001db7813c4f5eeb677b13d36feee2000978570bf13d7ba9c4f
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3383629896158) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 655508602233) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdbfafeef5b73b6edbc2fe7fbad01db781c0038000), (unpackWindows 9 3 5 0x627a9eb1ac6004c63132626022c0020000), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18713873053) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3383629896158) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 655508602233) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 5673113217
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd000c803c10c0f43f3d033c03001000c000f00c3c000c1
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c0fc30003c0f0f033f8000303cc8003e003f803c3
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 8233113217
noncomputable def c1648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10c30730c1cc0040cf00c00400c10c3c03f30cfcc03330000c00330cccc330f0
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfdcc3f40cfd0fcf4333dcccf73f3d0c0f43fc1cff0433c1cf30403c1ccf07303d
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1648tll c1648tlr
noncomputable def c1648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfe003f8c0fe03cf8033e30cf8cf3e000f8c03203ccb33fd00ff4c3fdcfff4c03e
noncomputable def c1648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccf0ff0f33c303f0c03c330ff8cffe0cf0f3fc3
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1648t⟩
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tll.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlr.values = true := by
  decide +kernel
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trl.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trr.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 9513113217
noncomputable def c1649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c04300100c0403f0000c030f0033c00ff0
noncomputable def c1649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff43cfd00ff43f3d00f040fc10c0f430fd
noncomputable def c1649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1649tll c1649tlr
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c0fc300ff80ffe0033c00fe03fc8003e033c8c03203cc800f200fc80cfe
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1649t⟩
theorem c1649tll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tll.values = true := by
  decide +kernel
theorem c1649tlr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlr.values = true := by
  decide +kernel
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1649tll c1649tlr (by decide +kernel) c1649tll_closed c1649tlr_closed
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 10793113217
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3d00f04303d0ccf43001000c030f0033c000c1
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf033f80fc30033c003e300c8033203cc800fe
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 12073113217
noncomputable def c1651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c010cfc03ff00c0040cf0000c000f00c3c03cf0
noncomputable def c1651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4333d0fcf4303d0fc0400c100f043c3d
noncomputable def c1651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1651tll c1651tlr
noncomputable def c1651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f233cc8c0f2333c8c332300c80c32330c80f32
noncomputable def c1651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0fc30033c0cfe000f80c3e003f80303
noncomputable def c1651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1651trl c1651trr
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1651t⟩
theorem c1651tll_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tll.values = true := by
  decide +kernel
theorem c1651tlr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tlr.values = true := by
  decide +kernel
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1651tll c1651tlr (by decide +kernel) c1651tll_closed c1651tlr_closed
theorem c1651trl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trl.values = true := by
  decide +kernel
theorem c1651trr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trr.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1651trl c1651trr (by decide +kernel) c1651trl_closed c1651trr_closed
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 15913113217
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf403c10c0f43001000c030f0033c000c1
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc00fe300c80f32000f80cfe
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 17193113217
noncomputable def c1653tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf04f3c13c007f00100307f0f0033c330f0000c030f03c3c03001
noncomputable def c1653tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3dcc3f43f3dcfcf4ff3dcc0f4f03d3ff07ffc10c0f7f03d
noncomputable def c1653tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c1653tlll c1653tllr
noncomputable def c1653tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fdcfff433fdccff4f3fdff3f403fdfc3f73cfd3f3f7c3fd
noncomputable def c1653tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ecfcfb303e3c0fbf03e03cc8003effff4c032f00c8303e
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1653tlrl c1653tlrr
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1653tll c1653tlr
noncomputable def c1653trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfeff3f80cfef33fb3cfecc3f8f0feffcf800fef03fbf0fe
noncomputable def c1653trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc33ff0f3ffe3fffbfffefcffbcffe0cffb33fe3cff83ffe
noncomputable def c1653trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c1653trll c1653trlr
noncomputable def c1653trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cff3f3fc0cfff33fc3cffcc3fcf0ff003ffc0ff0c3fff0ff
noncomputable def c1653trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff3cffff3fff0ffc33ffccffc0fff
noncomputable def c1653trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261375) c1653trrl c1653trrr
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c1653t⟩
theorem c1653tlll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlll.values = true := by
  decide +kernel
theorem c1653tllr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tllr.values = true := by
  decide +kernel
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c1653tlll c1653tllr (by decide +kernel) c1653tlll_closed c1653tllr_closed
theorem c1653tlrl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlrl.values = true := by
  decide +kernel
theorem c1653tlrr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlrr.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1653tlrl c1653tlrr (by decide +kernel) c1653tlrl_closed c1653tlrr_closed
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trll.values = true := by
  decide +kernel
theorem c1653trlr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trlr.values = true := by
  decide +kernel
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c1653trll c1653trlr (by decide +kernel) c1653trll_closed c1653trlr_closed
theorem c1653trrl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trrl.values = true := by
  decide +kernel
theorem c1653trrr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trrr.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261375) c1653trrl c1653trrr (by decide +kernel) c1653trrl_closed c1653trrr_closed
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 18473113217
noncomputable def c1654tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30430013c007f0013c3c3f0f0000c030f0cc3c00cf0
noncomputable def c1654tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fdcc0f43f3dcfcf7ffc13cf07f3c13ff04303d
noncomputable def c1654tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1654tlll c1654tllr
noncomputable def c1654tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccb3ffd300cbc032ccff4f3fd00ff7c3fd0cff7f3fd
noncomputable def c1654tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfecfcf8ff3effcfbf03e0c0fb303e3c0f83f3e
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1654tlrl c1654tlrr
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1654tll c1654tlr
noncomputable def c1654trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0cf3c3fcf0c0fc3f3ff8f003033fbccfef0ffbf003
noncomputable def c1654trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcfcfcff3fffcfff03f0c0ff303f3c0fc3f3f
noncomputable def c1654trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c1654trll c1654trlr
noncomputable def c1654trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcf3fcfcffff3fc0cffcc3fcf0fffc3ffccff
noncomputable def c1654trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffc0fffccffcf3fffcfffcfff
noncomputable def c1654trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c1654trrl c1654trrr
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c1654t⟩
theorem c1654tlll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlll.values = true := by
  decide +kernel
theorem c1654tllr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tllr.values = true := by
  decide +kernel
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1654tlll c1654tllr (by decide +kernel) c1654tlll_closed c1654tllr_closed
theorem c1654tlrl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlrl.values = true := by
  decide +kernel
theorem c1654tlrr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlrr.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1654tlrl c1654tlrr (by decide +kernel) c1654tlrl_closed c1654tlrr_closed
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trll.values = true := by
  decide +kernel
theorem c1654trlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trlr.values = true := by
  decide +kernel
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c1654trll c1654trlr (by decide +kernel) c1654trll_closed c1654trlr_closed
theorem c1654trrl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trrl.values = true := by
  decide +kernel
theorem c1654trrr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trrr.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c1654trrl c1654trrr (by decide +kernel) c1654trrl_closed c1654trrr_closed
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 21033113217
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f403fd0fcf40fc10c0f430fd003040ff00c0040cf0000c030f000fc003c1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc00ff03ff80fc3033fc00fe033f80f320fff4c032000f803fe
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 22313113217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf403c10c0f43001000c030f0033c000c1
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc00fe300c80f32000f80cfe
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 23593113217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd0c3f4303d0fcf43cfd00f043001003040cf0000c030f003fc00fc1
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff003fc0ffe03f0c0cff033f8003e003f803f2300c80f3203fc803fe
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 24873113217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd00f04303d0fcf43001000c030f0033c000c1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc0cfe03cc8003e003f803c3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 617113217
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff43f010030403fd0ffc03001000c030f00f3c03c01
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f0333fc8003e330c8cf3230fc80c3e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 745113237
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0307f3ccccf30f3cc0c004c0ccf033330f0000c030f0c003033cc
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcc003e03fcfc3fdc0ff4c3fd300cb0ff3
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 745113337
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c010fc0433cc0ff3030010f3c03ff0000c00c300c3c00f0c
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcccff2000f80c3e330c8cf3200ff40ffd300c8c3f2
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 745113357
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304003d0f0043fcc0c0043f010fc30300c0f0303cf0000c030f00ffc033cc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf303fcc0c3e33fc8003e003cccc3233cc80ffd03cf403fd300c8c3f2
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 745113557
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fdc0c803e3ff0c0100c0cf033f00c1
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 8489113217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ea764d92d400780ed8d55ea6001d2d400200edaad00089b36ab57a99d364b50000000c804045d9366e8011600008040458007690000000006000003638180011674d9ba00004703201
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bd00e9b4f22f49b26d3c0001db1c3f000076d5e4c00059b5793000166c70fc002363858e22f403b67188b20000382011676c7584045d9b1d61000800016388bd26cd9c6
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2053953749) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8e2c9b1d36b36276c536680ed4d9203a40038000), (unpackWindows 4 3 5 0x22f4022c0020000), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2053953749) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 11049113217
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd0cff4303d0ccf43f3d0c00400c1000c030f0033c003c1
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0ff30033c0ccf000f800fe300c8033203cc80cfe
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 21289113217
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 23849113217
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 23913113217
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f40c10f043f000c0cf03004c3d
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fccfe0ff803ec0c83f203f8ffe
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
