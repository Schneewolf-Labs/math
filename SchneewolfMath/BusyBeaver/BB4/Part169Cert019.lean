import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c844M : Machine 4 := unpackMachine4 2507045257
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e30cc00f03c700200c000c00c4c02
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 2507045337
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3038c3303c40300033002
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 2507045457
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f133c7cf1c0f0c3100c303000f00f1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0f303bc0e30cfc0f
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 2507045537
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x55280001ce8a85000071a42a80001ce80540000302000069dca040004677281000a000103800646319c4001807467100063a319c4000118ceec000000001800000034eec00003a33bb00018001a7100000003281
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c69190aa4631a46552918c691a94a3a31a4642a8e8c691954a3a31a462a1518c691a94a01d1a4642a8074691954a01d1a46a528003a918a85000ea4642a8003a91954a000ea462a140746918a853a31a46
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362771770) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150e8c62ac054000e8ab015007462ac002ba318a3000a001a28c00281d18a3000b18c628c0003a31617000b18cd17800000d1617000a034d17805401d154e0150e8c5538054463154e000ae8cd1780004631617
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c634d0aa46318d3552918c634e94a3a318d342a8e8c634d54a3a318d32a1518c634e94a01d18d342a8074634d54a01d18d3a528003a34ca85000e8d342a8003a34d54a000e8d32a14074634ca853a318d3
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22622181547) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548604238) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46337466034e318ba3103a200380030000), (unpackWindows 7 3 5 0x14a5154a21542a1402a00028000), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362771770) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22622181547) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548604238) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 3787053217
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3038c33003403003c7002
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 3787093217
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3038c33003403003c7002
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 3787173217
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x65280001ce8a86000071a43280001ce805400003020014e8c671400546319c5000a000103800500069c5000069dca040004677281000118ceea000000001800000034eea00003a33ba80000000ca0400501d19c5
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c69190ca4631a46652918c691a94a3a31a464328e8c691994a3a31a462a1918c691a94a01d1a464328074691994a01d1a46a528003a918a86000ea464328003a91994a000ea462a180746918a863a31a46
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362771770) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150e8c62cc054000e8b3015007462cc002ba318a3000a001a28c00281d18a3000b18c628c0003a31517000b18cd17800000d1517000a034d17805401d164e0150e8c5938054463164e000ae8cd1780004631517
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c634d0ca46318d3652918c634e94a3a318d34328e8c634d94a3a318d32a1918c634e94a01d18d34328074634d94a01d18d3a528003a34ca86000e8d34328003a34d94a000e8d32a18074634ca863a318d3
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22622181555) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548604494) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46337466034e318ba3103a200380030000), (unpackWindows 7 3 5 0x14a5194a21942a1802a00028000), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362771770) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22622181555) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548604494) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 8907045217
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33033cc0e3c38c33c00b30200c033003c70c2
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 10187045217
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08c02cc080f100c00310cc7002
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3cc333308c0e3c38f33
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 15307045337
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e30cc0f100c000c3033002
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 15307045497
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cc0ff03c700200c0c3cf0f0c0e
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 15307045537
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10a5000071a000a69dd038002c67740e01500000c08000000328100013b8ca04002800040e001ae8c67100004633bb4001a001a7100004677180000000006000001a771800000034eed0006c6319c4
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154a4631a46429518c69194aa4631a465528e8c69190a53a31a4652a8e8c691a94a3a31a46552807469190a501d1a4652a8074691954a000ea46a5280001ce94aa000ea46a528003a91a94a01d1a46
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462973237050) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8546318ab2a14e8c62ac05446318ab2a14003a2ac002ba318a3000b18c628c05401d18ab000118c5a5c054463355e00000345a5ca85463154e2a140019538a853a3154e0150034d57800280068a3
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552918c634e94a46318d3429518c634d54a3a318d3a528e8c634d4aa46318d34294e8c634d54a01d18d3a528074634d0a501d18d35528003a34e94a000e8d352a8074634d4aa3a318d3
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1420023621843) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837436373574) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x233b9a778c66034e318ba3103a200380030000), (unpackWindows 8 3 5 0xa528aa514aa214a2a1402a00028000), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462973237050) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1420023621843) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837436373574) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 16587053217
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc0ef03bc33f037cf130340f100c303033c7002
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 21707045217
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5431ef92e0150f7be4b9128000061a000a67ad038002bdeb40e0150033e4b80003d6328101500000c080003deb1800000000060000019eb1800000000ca04002800040e
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x112831ef83e2a24c7be0fa10831ef83e44a0063e0f8a89018f83e9420c7be0f9128000c83e8420063e0fa108000c83e942000018c8a89000683e942000320fa508018f83e
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890217522) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa89000c7c38420063df0e508000c7c3000af7bde8e108000c7c344a00031f0c0003def597000a0019e8ca893def83e9420f7be0f91283def83e0000033d65c002b1ef7a3
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5431ef7cb0150f7bdf2ca893def7c39420f7bdf0d1283def7c30150063df2d12831ef7c32a24c7bdf0e10831ef7c344a0063df0ca89018f7c39420c7bdf0e1083def7c3
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544769759171) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269955160126) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3def63de063c067800c7bd667ac0030000), (unpackWindows 7 3 5 0x54491284a10842002a00028000), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890217522) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544769759171) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269955160126) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 22987045217
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842000018ca5080000632000a033e4b8002b1ef92e000af7be4b80540000302000a000103800019eb2810000000060000000032810000f7aca04b28000061a
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x164c7be0fa1083def83e8420c7be0fa50831ef83e2ca0c7be0fa508018f83e2ca0063e0f8b28000c83e842000320fa508000c83e8420063e0f8059018f83e
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23890782270) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8420063df0e508018f7c394200031f0cb28000c7c301640031f0c0003def597000a0019e8c00000cf5972ca0f7be0f80593def83e0000c7bd65e108000c7c3
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac7bdf2c002bdef7cb2ca0f7bdf0c0593def7c3000a063df2c05931ef7c38420f7bdf0e50831ef7c30164063df0e10831ef7c32ca0c7bdf0e5083def7c3
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766653298627) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544833067070) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7bd8f7818f019e00300030000), (unpackWindows 6 3 5 0x591650942108400028000), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23890782270) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766653298627) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544833067070) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1035373297
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c000c00c0c3003c00f1
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b03203370cd00cb00e
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 395373397
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00330334c0320c03b000c003c73030000c030300003000cd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1035373597
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040002623281001c04c5352eac0131ab0c33004c6ac000745314d4000a04c6aa0aa9000048cc32400012330c3800018000000000600aa38000180000114c4600aac0131ab0
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa04c5438002c53150e66180000e08055000038256180000e08002800050e561898d6f855752635be165d498d6f85986000391d0154000e475586000391d015498d6f859862635be1
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40064789) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x661800271180552629c4665d400271180550009c4655d400271195860009c46bab114c589b0cc01316262ab114c5898aac0131626bab0000189b0cc0000626bab004c589b0cc4531626
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158600098cb6618002632c00026298bbbaaf14c555b0cbc5315560154002632eeab8131556c32e04c55599862629c4665d498a71195862629c462aae04c5558aabc531556
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474555976774) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365667366) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4531026298a40048000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40064789) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474555976774) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365667366) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1099373597
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c3000f30f1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3333bcce03cf00ec334032c0c8c0e
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 6155397217
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333bcce00cf00ec334032c0c8c0e
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 11915397217
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f0c03800033000c00cd303373030000c03030003c4c032
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 20491397217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038ccef33b03203370cd00cb00e
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 25355397217
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45b0000e07716c000381d0000b7cd85400000032810000b78ca04054000381daa2c05be780002816f9a02a2c05be782d83800018000000000600a8380001800000f5bc602d8b016f9e0
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb62c00030b8a8b016fc2e2a2c00030b8002816f40e000af5bd03aa8b0000c2ec5b00000e08054000038245b00000e0916c2df3ad94550b7ceb671542df3ad9c5b0b7ceb64002800040e
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22596762329) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45b0b7aecfb16c2debb3e4550b7aecfb16c000bb3e0150b7aecfb1542debb3ec550002ecf8054000bb3e4550002ecfaa8b3d6fc2eb62c05bf0b8a8b3d6fc2eb62cf5bf0b916c000bb3e
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6016f5cf0018f5bd73d16c000b7c30000b7adecc054000b7c3c5b0002df0ed8abd6f44e2a20000163ca8abd6f44eaa2a05bd13ad8a816f44eaa2af5bd13ad88000058f
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724374582350) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923532057646) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3d6f02deb7ac0058000), (unpackWindows 13 3 5 0x62d845b16c5aa8b1516b62b5454a8ae2a8455002a00028000), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22596762329) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724374582350) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923532057646) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 25419397217
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3380f3c3ccc0e00cb032c038cce
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 75413297
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33300c00c30000c3ccc3f330c0030333030cc3c33000cc00030c00c33030c0cc33330
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1f33c43cf1c33c7c0f1033c4ccf1c03c7f30c003c7330cf0c30330c3cc30c0f1
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cbc0f2333c8c0323f337fccd303c83ccd33337cccd03337fcf130337c0cdc33373ccd
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc3c330cccc3f030f00c33030c0cc33000ff30e0000f330ecc038330e3cc3800c3
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 139413297
noncomputable def c869tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xab3a69a5a1571a7a580ab3003a5a052b56225455c008bd62acc3a69682950ce7130014339328005d6c4ca2a440003000000000c00a1c0003000004cc0c00a575b1c4c
noncomputable def c869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x31a800da452957a5c5c452800ce1d0003933054002c4cc159ea003691400000c5010003031404a9e96b5a82a70dad6a15c436b5a8571a5ad6a1c5800080d
noncomputable def c869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 45259138432) c869tll c869tlr
noncomputable def c869trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x5280007020050002839c82969ed57200da7b56280369ed58a0a5a7b571a83a5acd9eaa696b34a55ad58c514a7a59e24529ad6c9d9ea0e96b371aa9a5acd
noncomputable def c869trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xa89ad606355c6b582cd5c4022abe2a769eaa595c5a7aa9655c00358ef1a836b37a9eaa5acde852ac4d532c6a0004488528e4d5329ea0dacdeb1aa96b37a
noncomputable def c869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 355666446) c869trl c869trr
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 44368130417) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0x6b5d6ca690e969ea5a0dab133930ce4cc008003000), (unpackWindows 10 2 6 0x571c6a9ea2a72a255c29514a005000), c869t⟩
theorem c869tll_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tll.values = true := by
  decide +kernel
theorem c869tlr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tlr.values = true := by
  decide +kernel
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 45259138432) c869tll c869tlr (by decide +kernel) c869tll_closed c869tlr_closed
theorem c869trl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trl.values = true := by
  decide +kernel
theorem c869trr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trr.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 355666446) c869trl c869trr (by decide +kernel) c869trl_closed c869trr_closed
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 44368130417) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 203413297
noncomputable def c870tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c03030cc0c30330
noncomputable def c870tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c33300c3ccc3f3300c030030c
noncomputable def c870tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c870tlll c870tllr
noncomputable def c870tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c40cf1c33c400f1ccc30f30cfcc3300f1
noncomputable def c870tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337fcf10f3c73cf13f3c400cd
noncomputable def c870tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c870tlrl c870tlrr
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c870tll c870tlr
noncomputable def c870trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8fccdff3343ccdc3334cccdf33373ccd
noncomputable def c870trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x38ccf2f33cbc0f2300c800f2303c80cf2
noncomputable def c870trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c870trll c870trlr
noncomputable def c870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf330f0cc33330fc0c3c030cc0c30330cc0033cc3bf30e0cc38300e00c3b030eccc3800c3
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c870t⟩
theorem c870tlll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlll.values = true := by
  decide +kernel
theorem c870tllr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tllr.values = true := by
  decide +kernel
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c870tlll c870tllr (by decide +kernel) c870tlll_closed c870tllr_closed
theorem c870tlrl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlrl.values = true := by
  decide +kernel
theorem c870tlrr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlrr.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c870tlrl c870tlrr (by decide +kernel) c870tlrl_closed c870tlrr_closed
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trll.values = true := by
  decide +kernel
theorem c870trlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trlr.values = true := by
  decide +kernel
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c870trll c870trlr (by decide +kernel) c870trll_closed c870trlr_closed
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 395413297
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf100337300cccc3000f100cc03330000c03030cc0c33330
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330c330e3000cc0c3303c8ccf203334cccd300c8300e
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 459413297
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c3cc33300cfc030330c00cc03330000c33030fc0c33330
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4f331fccc400f1fc0c433310c0c730313c0c73331
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cbf032303c8f0f233334c0323c337f0cd03334f032
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf330cc0c3f030cccc30cc38c0033f3cbfcf20c03bc003
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 523413297
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa6807bdc801543dda9100556f76a44545a000f7200028076ca800000000600aa3800018000016cb8600002ef76ca8
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6ed97150000000ca0400065c328100003b65c54aa88076464545a3def720aa6ef7bdc8545bbdef720aa8ef76464
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731905506760) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa8ef726a2000a0001438002db2e50e2aa201c9a88aa8ef7bb352aa201eecd40550f7bb350155bdeecd40550000382
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaa6f7b95b54503dee56caaa0f7b95b5451bdee56d514000395b0155bb662e80550f726d20155bdc9b48aaa007b95b
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832584890) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817028893) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x37bd8f7b00f7bb6476cef7600ed6cb80018000), (unpackWindows 4 3 5 0x2aa202a80028000), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731905506760) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832584890) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817028893) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 715413297
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337330c003c40cf10ccc33330000c3303000cc3300c
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf30cc38c033303ccccf233334c032303c8300e
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 779413297
noncomputable def c875tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c33030fc0c0c330
noncomputable def c875tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0c030330c0c33033c00c00033000c30033300c
noncomputable def c875tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c875tlll c875tllr
noncomputable def c875tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f30c0c0c730310cc33330cc0c30c30cf0c30f30c
noncomputable def c875tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4ccf10c3c40cf1c33c7ccf1
noncomputable def c875tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c875tlrl c875tlrr
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c875tll c875tlr
noncomputable def c875trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33337f0cd033370ccd30337c0cdcc034330dccc34f0cd
noncomputable def c875trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2f00c8f032303cbfccd0f3373ccd3f334c032
noncomputable def c875trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c875trll c875trlr
noncomputable def c875trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cff30e000cf00330cc3b330ef33c8300e3c038f30e
noncomputable def c875trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccc0f3c0ccc00f3c03cfc0f3
noncomputable def c875trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c875trrl c875trrr
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c875t⟩
theorem c875tlll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlll.values = true := by
  decide +kernel
theorem c875tllr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tllr.values = true := by
  decide +kernel
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c875tlll c875tllr (by decide +kernel) c875tlll_closed c875tllr_closed
theorem c875tlrl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlrl.values = true := by
  decide +kernel
theorem c875tlrr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlrr.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c875tlrl c875tlrr (by decide +kernel) c875tlrl_closed c875tlrr_closed
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trll.values = true := by
  decide +kernel
theorem c875trlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trlr.values = true := by
  decide +kernel
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c875trll c875trlr (by decide +kernel) c875trll_closed c875trlr_closed
theorem c875trrl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trrl.values = true := by
  decide +kernel
theorem c875trrr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trrr.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c875trrl c875trrr (by decide +kernel) c875trrl_closed c875trrr_closed
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 843413297
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cfccc333303ccc3300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4f30c0cc33330cfcc330cf1
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf2303cbc0f2300c8fccdff33730320f334cccdf33340ccd0c33730cdc33373ccd
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3300ccf30efcc38330e0c03b300eccc3800f3
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1035413297
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1770ca040000e977152aa201d1170aa8cdb445c0000000ca04aa8cdb36a0000a01d2ea000052ee18000000000600aa380001802aa201cda80002cdb4ba8
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15140e6d9d35450d9b674c0550e978ba0154da5e2e951400039d301540000e08002800050e0154000e8740550e6da450154d9b6914002d2ee50e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57243413) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda5c74bcdb400e936cc039d2ee6cda39b40018000), (unpackWindows 4 3 5 0x2aa202a80028000), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57243413) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 1099413297
noncomputable def c878tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c878tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7330c3cc33f30c30c33c30ccc030030cc0c30330c
noncomputable def c878tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c878tlll c878tllr
noncomputable def c878tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c43cf1cf3c4fcf1c33c4ccf10c3c730f1033c7ccf1
noncomputable def c878tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337f3f10033700cd0cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c878tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c878tlrl c878tlrr
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c878tll c878tlr
noncomputable def c878trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032f00c8fccdff3370032f33343ccd033370ccd333373ccd
noncomputable def c878trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3bc00e0c038f00e333cbccf2303cbc0f2c33c8c00e
noncomputable def c878trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c878trll c878trlr
noncomputable def c878trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf338f0cefc3383ccefcc3830ce0cc3b330e3cc3b30ce
noncomputable def c878trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f3ff338c033003cfc0f3
noncomputable def c878trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c878trrl c878trrr
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c878t⟩
theorem c878tlll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlll.values = true := by
  decide +kernel
theorem c878tllr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tllr.values = true := by
  decide +kernel
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c878tlll c878tllr (by decide +kernel) c878tlll_closed c878tllr_closed
theorem c878tlrl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlrl.values = true := by
  decide +kernel
theorem c878tlrr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlrr.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c878tlrl c878tlrr (by decide +kernel) c878tlrl_closed c878tlrr_closed
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trll.values = true := by
  decide +kernel
theorem c878trlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trlr.values = true := by
  decide +kernel
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c878trll c878trlr (by decide +kernel) c878trll_closed c878trlr_closed
theorem c878trrl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trrl.values = true := by
  decide +kernel
theorem c878trrr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trrr.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c878trrl c878trrr (by decide +kernel) c878trrl_closed c878trrr_closed
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 1291413397
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc033330c003c703300ccc33030000c3003000cc33330
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003ccc0fcc038330eccc38c0f2333c8cccd303340ccd300c8300e
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
