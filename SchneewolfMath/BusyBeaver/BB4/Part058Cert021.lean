import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2525M : Machine 4 := unpackMachine4 12353917487
noncomputable def c2525tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xecdbd15755d600013d1570ed580013dd570ed58ecdbd00055d600013d000029d40000000000100ecda700000100000ab000001000013dae1da9d4
noncomputable def c2525tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4f66d00ab8eba4f66daeabaaf54f66d00000382000050000058a00009ae1daaf500000000022814f66d00002a9d0000500002aad4f66d00abaaf5
noncomputable def c2525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4166864887700832) c2525tll c2525tlr
noncomputable def c2525trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xc3b55c2700000c3ad8483027b30000068b00000000558170000000ab04830000900055ec200009c3b55ee200009ae1d6ee20000076ab8483
noncomputable def c2525trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d570eb77027b31570e6eb027b3d570e6eb000091570eb770013d00ab874f027b300055c37027b315755c37027b3d5755c370013daeab874f
noncomputable def c2525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2921163815) c2525trl c2525trr
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1396850849189562) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xaeaba00abaae1daaeab800ab8ae1d6d575515755c3b5500055d570e1570e0000200000), (unpackWindows 6 4 5 0x13d027b34f66d000090000500000), c2525t⟩
theorem c2525tll_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tll.values = true := by
  decide +kernel
theorem c2525tlr_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tlr.values = true := by
  decide +kernel
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4166864887700832) c2525tll c2525tlr (by decide +kernel) c2525tll_closed c2525tlr_closed
theorem c2525trl_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525trl.values = true := by
  decide +kernel
theorem c2525trr_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525trr.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2921163815) c2525trl c2525trr (by decide +kernel) c2525trl_closed c2525trr_closed
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 3) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1396850849189562) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 12353917527
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff20cccc3200c433130f4cf2
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 12353917547
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cf33c8ffd30c8ff230f7ffc00c7c3c0003c00f3f0cfd
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 12353917587
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7f3c00c7cc00003c00fc03c3c
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f033c03330c8f3233c8333
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 12545917467
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32f0f433130f4f3dfcf3cc0f0f3f000003c000300031
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003fcf2fcc8cf200cfc0f
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 12545917547
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfc0303cc00003c00fc03fc0
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83333ff4c3230f4f3d33f4f32
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 12616317207
noncomputable def c2531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc40cf1333c4c03100000f000000c4c0f1
noncomputable def c2531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80ffd33ff4ccfdcc0f4c0fd033f4c3fd
noncomputable def c2531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2531tll c2531tlr
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033f3ff30033c0ff30cfcf33f30ffcf333300ccc33330cf3b300e0cc3b330e0ff3803f3
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c2531t⟩
theorem c2531tll_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tll.values = true := by
  decide +kernel
theorem c2531tlr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tlr.values = true := by
  decide +kernel
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2531tll c2531tlr (by decide +kernel) c2531tll_closed c2531tlr_closed
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 12645117207
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf30f8c323cc8f3e30f403103c7f000003c00f300f3d
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 12648317207
noncomputable def c2533tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbefb37530e22bed1d4c388afb4c4f0e2fbed313c388afb37530e2fbe8053c388afb3c4f0e00568000100000000004022b380001008afa014f0e2fbecf13c38
noncomputable def c2533tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f4c4f6e405bcdd4db9000a000a6d405b8053db9016f3c4f6e6fb880005895c56000a67400051c928100000008a040004dc92818ae20001627715800299d
noncomputable def c2533tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3281038167096) c2533tlll c2533tllr
noncomputable def c2533tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5629e27d77158a789f5bee337517862b8d1d45e1bee347517862b8d3135e1bee34c4d7862b8cf135e18ae2014d786fb880535e1bee33c4d7862b8cdd45e1
noncomputable def c2533tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb89bae98002ba8eba6dc560000e08002800068a000a29bae9b715ba989f52df6ea627d4b7de2789f55c5789e27d7715e2789f55c56ea627d57158000382
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789613873653) c2533tlrl c2533tlrr
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24647650745) c2533tll c2533tlr
noncomputable def c2533trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2df6ea623397158a6eed22df789e2339715ba988cedc56ea62338b7d8a788ce5c5789e23397158a788cedc56000a338b7d80028cedc5629e233b715e2788ce
noncomputable def c2533trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13751c5c00051d4717000029b920c0003a8e4830000014dc5d715ba8eed2dc56ea3bb4b715e26eed22df629bbb49715e26eed22df789bbb48b7dba8eed2
noncomputable def c2533trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3785353522898) c2533trll c2533trlr
noncomputable def c2533trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc5629ba91cb7d8a6ea478ae34751cbefb8d1d472f5c5629ba91efb8d31372f8ae33751cbefb8cf1372fbee2014dcbe2b8cf1372f8ae34c4dcbefb8cdd472f
noncomputable def c2533trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bcdd476f016f4751dbc002ba8ea5f016f3c4ddbc05bd31376fdc56ea3a91cb7dba8ea47dc5789ba91cb7de26ea475c56ea3a91c002e26ea5f
noncomputable def c2533trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586422540871) c2533trrl c2533trrr
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988892463) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319337678) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a98c4f029e28ea4dd4a6273c4c029ba8ec4dc29b80010000), (unpackWindows 8 3 5 0x2df602defb8c571dc56b8ac0028000), c2533t⟩
theorem c2533tlll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlll.values = true := by
  decide +kernel
theorem c2533tllr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tllr.values = true := by
  decide +kernel
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3281038167096) c2533tlll c2533tllr (by decide +kernel) c2533tlll_closed c2533tllr_closed
theorem c2533tlrl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlrl.values = true := by
  decide +kernel
theorem c2533tlrr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlrr.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789613873653) c2533tlrl c2533tlrr (by decide +kernel) c2533tlrl_closed c2533tlrr_closed
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24647650745) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trll.values = true := by
  decide +kernel
theorem c2533trlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trlr.values = true := by
  decide +kernel
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3785353522898) c2533trll c2533trlr (by decide +kernel) c2533trll_closed c2533trlr_closed
theorem c2533trrl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trrl.values = true := by
  decide +kernel
theorem c2533trrr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trrr.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586422540871) c2533trrl c2533trrr (by decide +kernel) c2533trrl_closed c2533trrr_closed
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988892463) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319337678) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 12673917227
noncomputable def c2534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cc303cc030333000003000f003f00
noncomputable def c2534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7f3130f7c31fc3003130c4f31
noncomputable def c2534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2534tll c2534tlr
noncomputable def c2534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303cbcf200ccf32fcf4c32f0cbf32
noncomputable def c2534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2534trl c2534trr
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2534t⟩
theorem c2534tll_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tll.values = true := by
  decide +kernel
theorem c2534tlr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tlr.values = true := by
  decide +kernel
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2534tll c2534tlr (by decide +kernel) c2534tll_closed c2534tlr_closed
theorem c2534trl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534trl.values = true := by
  decide +kernel
theorem c2534trr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534trr.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2534trl c2534trr (by decide +kernel) c2534trl_closed c2534trr_closed
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 12673917327
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03c833330c8c3d3cf4f323c3000c3033f000003c00f300031
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 12673917347
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c30ccc00c7cc00003c00fc00c0c
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0fc833303ccf320cf4f3d30c80f2
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 12673917387
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c333003c0f230c8f3200ccc3d3c30031f300000f003f003030f3d
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 12673917427
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf3cc8f3d30c80f200c4c3c3cf3f000003c00f300c3d
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 12673917467
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32f0f403130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003fcf2fcc80f200cfc0f
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 12673917527
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f03c0ff03f000003c00f300c3c
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333033ccf23cc80f23fc8c3d3cf40313ff3ffc0cc4c32
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 12673917547
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffcf303fc00003c00fc00c3c
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f20ccc3f330c8f323cf40fd0ff40f2
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 12673917587
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf3cc8f3d30c80f200c4c3c3cf3f000003c00f300c3d
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 14081917227
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30c8c3df0f7c3230c7c0c00c7c0000030003033c31
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 14081917247
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f4c3203fc0310003c003033031
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 14465917267
noncomputable def c2545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f003303cc00c033000000c00f000f00
noncomputable def c2545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c31f0c403dfc300310c3330c3c33031
noncomputable def c2545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2545tll c2545tlr
noncomputable def c2545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0cb3323cf7f3df0f433dccf7032
noncomputable def c2545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc30ccc303cb0f2030fcc3
noncomputable def c2545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2545trl c2545trr
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tll_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tll.values = true := by
  decide +kernel
theorem c2545tlr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tlr.values = true := by
  decide +kernel
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2545tll c2545tlr (by decide +kernel) c2545tll_closed c2545tlr_closed
theorem c2545trl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trl.values = true := by
  decide +kernel
theorem c2545trr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trr.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2545trl c2545trr (by decide +kernel) c2545trl_closed c2545trr_closed
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 14529917267
noncomputable def c2546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c2546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c2546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2546tll c2546tlr
noncomputable def c2546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323ccbf3d0cf733d3cf7032
noncomputable def c2546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fccc3f3c80c3c30fcc3
noncomputable def c2546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2546trl c2546trr
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tll_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tll.values = true := by
  decide +kernel
theorem c2546tlr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tlr.values = true := by
  decide +kernel
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2546tll c2546tlr (by decide +kernel) c2546tll_closed c2546tlr_closed
theorem c2546trl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546trl.values = true := by
  decide +kernel
theorem c2546trr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546trr.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2546trl c2546trr (by decide +kernel) c2546trl_closed c2546trr_closed
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 14657917267
noncomputable def c2547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3303cc03030f000000c00f003f00
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb33d3cf4c3dc0c403dc0f433d
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2547tll c2547tlr
noncomputable def c2547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003ccc8f32c3cb003
noncomputable def c2547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03fc30ccc300fc33f
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2547t⟩
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tll.values = true := by
  decide +kernel
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tlr.values = true := by
  decide +kernel
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547trl.values = true := by
  decide +kernel
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547trr.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 14593917287
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32c00c0310003c003030c3d
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 14913917287
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc32c0cc0ff00c70310003c003030c3d
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 15233917287
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0cccf2f3c80fff0f403130f4c0c0003c00f030c32
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 14081917327
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3d30c8c0c0003c000030031
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 14593917347
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c30cc00003c00fc03cc0
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf32030cc3230f433d3cf4332
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 15233917347
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f203ccc3230f433d3cf4f32
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 14085117367
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 14088317367
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 14101117367
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 14104317367
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c003030c3d
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 14120317367
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4c31f0c7c0c0003c003030031
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e30cbc3200fbc3e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 14123517367
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200f80310003c003030c3d
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 14139517367
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80f200f80310003c003030c3d
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 14593917387
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c3c03f000000c00f000cc0
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80c300fcc3230f433d3cf4332
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 15233917387
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc00c7cc03030f0c3c03f000000c00f000cc0
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f300fc33f30c8f3230f433d3cf43f2
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 14081917427
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f4c3230f0000f000031
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 14081917447
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc32f0f4c3203fc031f0c4c3c0003c00f0f0c3d
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 14081917467
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cbc3203fc03130f4c3c0003c00f0f3c3d
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 14913917487
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3330cbc3203fc03130f4c3c0003c00f0f3c3d
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 15169917487
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc33f0fccff
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 14081917527
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c0003c000f03c3c
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf23fc8c3dfff00310cc4c32
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 14465917547
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf320f0c0fd30f4f3d30c8f3cff00c3cfc00000f000300f300031
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 14593917547
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80c30f0cc320cf4f3d03f4332
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 15105917547
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7cfc3ff3ffc30f3c3c0003c000f00cfc
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff20fcc0ff3ff4c3203f4cfd0ff4cf2
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 15233917547
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc3203f43fd0fc8ffc00c4c3c0003c0033f0c3d
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 14085117567
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3203c80ce30f00310003c0000f0c3d
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 14101117567
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3380ff30c8c3d3cf4f323cf3cc030f03000003c00fc00031
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 14117117567
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 14120317567
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 14123517567
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30fbc3e03fbcfe
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 14126717567
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 14133117567
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe0fc8ff230f4c3233c80fe
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 14139517567
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff80ff30c83f203f8ffc00c4c3c0003c0033f0c3d
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 14081917587
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f4c3230f0000f000031
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 15361917207
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c80ff00c4000f000c3d
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 16645117207
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3038c32f0cbc0e30f4c31f0c7c00000300000c7c3d
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 16648317207
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30c8c0e03ff0310003c0000c4c3d
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 17739517207
noncomputable def c2585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038c32003b00efff40320ff73fd3ff7032
noncomputable def c2585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2585tll c2585tlr
noncomputable def c2585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c2585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2585trl c2585trr
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2585t⟩
theorem c2585tll_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tll.values = true := by
  decide +kernel
theorem c2585tlr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tlr.values = true := by
  decide +kernel
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2585tll c2585tlr (by decide +kernel) c2585tll_closed c2585tlr_closed
theorem c2585trl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trl.values = true := by
  decide +kernel
theorem c2585trr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trr.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2585trl c2585trr (by decide +kernel) c2585trl_closed c2585trr_closed
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 17867517207
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcec038c0e30c8032c0c800ec0f703100f7c000000c0000c4c3d
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3f33fcf0ff33cc0f3c3cf3ce33383ce3f383f3
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 16718717207
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec00c0ffc0c4c3d0003c0000c4c32
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 17038717207
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d0c00f000000c00f003f00
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc0c0c3c30cf0e30c8f32303b003
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 17102717207
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff03bc32303b003f0f7c3130f40310003c0030c4c32
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 17166717207
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec00cc3d0003c0000c4c32
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 17230717207
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003300c03f30f4c320003c0000c4c0e
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 17742717207
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0ccc0ef0380fff0f7cf130f40310003c0033c4c32
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 17870717207
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03333cc0ff3038c3d30c80310003c00c0c4cce
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 16661117227
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 16661117247
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 16661117327
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 16661117347
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c000030c3d
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 16661117447
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4c3c0003c0000f3c3c
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc0ef0f4c32f0cbc0e
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 16661117467
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230380310003c0000f0c3d
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 16661117527
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0cfcf3f03c00003c00030003c
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33c8ff23038c3dfff00310cc4c32
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 16661117547
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230380310003c0000f00f1
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 16661117567
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3100f0c3c3cf3f000003c000c03cc0
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03380f23cf4c323cc8c0e
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 17048317207
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3c380c33cc8f3d30c8c0e00f7cc000c43000003c00fc00c3d
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 17176317207
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403100f4cc00003c00fc03cc0
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e030cf323cf4c320cc8c0e
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 17240317207
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc303030cf0e3cc8c0e000cf3d00f4c3df300000f003f0000c4c32
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 17051517207
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfc03cc000c43000000c00f000f00
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e030cf323cf403230c800e
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 17243517207
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403100f4c3d3c03f000000c00f003cc0
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c303030cc0e30c8f320038f0e
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 16670717207
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e00fcc3d0003c0000c4c32
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 16677117207
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8c3e00c4000f000c3d
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 16680317207
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ef0c8c3e03fcc3df0f40310003c00f0c4c32
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 16683517207
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03ffc3d30c80310003c0030f7c32
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 16750717207
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3ef0c8c3ef00fc3df0c4c3d00c4000c003c0030c4c32
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 17134717207
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00cc3d0003c0000c4c32
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 17198717207
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00cc3d0003c0000c4c32
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 17262717207
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3ff0cbc3d30c80310003c0030f4c3e
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 17390717207
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 17774717207
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfd30cbc3230f7c3d0003c0000c4cfd
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff33fbcfef0cccff
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 17838717207
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3333fbcfef0fcc3e30cbc3230f4000f000031f0f7c3e
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 17902717207
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 16693117227
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80cc0003c000030031
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 16693117287
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e00fc0310003c000330c3d
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 16693117327
noncomputable def c2622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ff3cc8f3d30c8c3e00c7cc003303000003c00fc00c3d
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  decide +kernel
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 16693117347
noncomputable def c2623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fcc3d30c8cf203300310003c00f030331
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  decide +kernel
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 16693117427
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80fc0003c0030f0031
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 16693117447
noncomputable def c2625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2625t⟩
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  decide +kernel
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16693117467
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 16693117487
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c0003f3cfc
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0c8c3ef0fbc3f
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16693117527
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c000f000fc
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcff230f8c3200c433130f4cf2
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16693117547
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff80ff30c8c3e33f80310fc40fc0003c000ff0c3d
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16693117567
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c000f00cfc
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe0fc8ff230f4c3233c8c3e
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16952317207
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e0f0cc3d0003c0000c40fd
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 17080317207
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e0f0cf3203f4c3230f8c3dff00031fc00000f000300f300f3d
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 17272317207
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0cf3e30c8f3230f8003
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 17592317207
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff4c3230f40fd0003c0000c4cfd
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffe33fbcfe3ff83f3
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16699517227
noncomputable def c2635tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c0003c0000300cc
noncomputable def c2635tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f4031cf30fccff33031
noncomputable def c2635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2635tll c2635tlr
noncomputable def c2635trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3ecfc8ff2ffcbc3e
noncomputable def c2635trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c2635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2635trl c2635trr
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tll_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tll.values = true := by
  decide +kernel
theorem c2635tlr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tlr.values = true := by
  decide +kernel
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2635tll c2635tlr (by decide +kernel) c2635tll_closed c2635tlr_closed
theorem c2635trl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635trl.values = true := by
  decide +kernel
theorem c2635trr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635trr.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2635trl c2635trr (by decide +kernel) c2635trl_closed c2635trr_closed
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 16699517287
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff230c8c3df0f43f200c4fccff30ccc0003c00f333031
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33ffcff03ffffec0ff0ffcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 16699517327
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e03f83f230c8f3230f8c3d3330031f300000f003f000c30f3d
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 16699517367
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4ccc00c4c3df300c0c0003c00fc00f0c
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cf8f3e03f803e3cc80f20fc8c3e
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 16699517387
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcbcf20fcbc32f0f4c3233c80313f33fcc3330000f003c0cf330c3d
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcf3ff0fc33ffcffffe0ff8ffe33f8c3ef0f80fef3f8c3f
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 16699517427
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d30cbffc00c4c3d33f3cfc0003c00f0f0ffc
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80ff33fbcfe30fbc3e03f83fe
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 16699517447
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcbc3df3f7ffd3ff00310003c0033f0c3d
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe03fccfff3f83fef0f80fe33f8ffe
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 16699517467
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c3d30c8ffc0003c0033f0031
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbcfef0f80fe33f83fe
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 16699517487
noncomputable def c2643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230fbc3d30cbc323ff00310003c0033f0c3d
noncomputable def c2643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f03fccff0ff8ffe03f8cfef3fbffe
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tl.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tr.values = true := by
  decide +kernel
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 16699517527
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fc8c3e03f8cf20cc4c3d30c83f2
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 16699517567
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff80ff0fc8c3e03f803130f4cfc0003c003ff0c32
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 16699517587
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff33f8c3e03f83fe30c803130f4cfc0003c003ff03f2
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 16702717207
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8c3e00c4000f000c3d
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 17985917207
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cbc03f0ffc3df0c4c3d00c4000c003c0030c4c32
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 18165117207
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf7c03d0c0f4f0c00000330003c0000031
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f003fcf0c30c0cbc03e3c00c303f
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 18168317207
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03ec0c8ffdfff4c320ff4cfdf3f40fd30f7c3dc3f73fd
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2650tll c2650tlr
noncomputable def c2650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3030fffef00f0c3cffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fffc3cf0cfc330ff0ff
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trl.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trr.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 18305917247
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc32f00cc3f00c70310003c003030c3d
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 18305917267
noncomputable def c2652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c3303cc030333003c03c000000c000c03f00
noncomputable def c2652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf403dc0f4c3dc0c4c313c33f0c00c7c31
noncomputable def c2652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2652tll c2652tlr
noncomputable def c2652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ff03fcc80f2c3cbc32cccb0323cf7f3d30c8f32
noncomputable def c2652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3f03ff0ff30ffc3fc30ccc3f30cf3f
noncomputable def c2652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2652trl c2652trr
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tll_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tll.values = true := by
  decide +kernel
theorem c2652tlr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tlr.values = true := by
  decide +kernel
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2652tll c2652tlr (by decide +kernel) c2652tll_closed c2652tlr_closed
theorem c2652trl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652trl.values = true := by
  decide +kernel
theorem c2652trr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652trr.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2652trl c2652trr (by decide +kernel) c2652trl_closed c2652trr_closed
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 18305917447
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cbc03f0ffc3df0c4c3df0f0000f000c3c00c4c32
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 18305917467
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc32f00fc3ff0f403130f4c3c0003c00f0f0c32
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 18305917547
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4c3c3cf0031fc03cc00003c000c03fc0
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ffc0fcc330c8f32f00c3c3
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 18369917207
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d0003c0000c4c32
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 18437117207
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f40310003000f000c31
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f303bc0ef00fc3f
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 18440317207
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0ef00cc3fc0c4c3d0003c0000c4c32
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 18456317207
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d30c803d30f433d3303cc00003c00fc00031
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc330fcf3ff00ff033cc8c0e3c380c3
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 18472317207
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0fbc03f0ffc32f0f4c32f0c4000f00003130f4c3e
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 18475517207
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3ff0cbc3d30c80310003c0030f4c3e
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 18625917207
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d30c80310003c0030f7c33
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 18753917207
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d30c80310003c0030f7c32
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 18945917247
noncomputable def c2664tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc00000f00003f00f0cc
noncomputable def c2664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fd0c0f400fd303f4c03d3ff30003103cc7c03d
noncomputable def c2664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2664tll c2664tlr
noncomputable def c2664trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330c0c833f20ffc8cffd30ff7c3fd03ff7cffd
noncomputable def c2664trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0ffccfff30c0fcf3f33c3cc03f30cfcc0ff3
noncomputable def c2664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2664trl c2664trr
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2664t⟩
theorem c2664tll_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tll.values = true := by
  decide +kernel
theorem c2664tlr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tlr.values = true := by
  decide +kernel
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2664tll c2664tlr (by decide +kernel) c2664tll_closed c2664tlr_closed
theorem c2664trl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664trl.values = true := by
  decide +kernel
theorem c2664trr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664trr.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2664trl c2664trr (by decide +kernel) c2664trl_closed c2664trr_closed
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 18945917447
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff0f403130f4cfc0003c00f3f0c32
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 18945917547
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f433130f4cfdfff0cfcf3f03c00003c00f0f0031
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc330fcccf2fff4c323fcbc3f
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 19009917207
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f4c3d0003c0000c7c3d
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 19086717207
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fc03f30cfc33c0ff0ce30c80cec0c4000f00003130f4cce
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 19112317207
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff33fbc3d30c80310003c0030f7cfe
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 19115517207
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff3fbc33f0ffc3e30cbc3230f4000f000031f0f4cfe
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 19118717207
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff33fbc3d30c80310003c0030f7cfe
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 19134717207
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3233f8c3d0003c0000c7c3d
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 20481917227
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03103cc4fcccf3c30f0cc000c703c03cf00f00000003000000f03c00c
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ffccffccfc800fff03fc3032cc0c83f3d0c0f7303dcfcf433f2
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 20545917247
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ba40001225d248002b9d00000008a04ab70002954cadc000a5500005e222812adc2bc59200558057d445e56015f510055800010000000000402493800010000002bc44032b70af1648
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55805576b5e560155dac00000578972af22bc56cb2bc8af15b25ba4015e29dd248000382000a0001628abd0002add015778b32e5795de2ccb9caf4000ab740028af158a
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099821) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bc40010000), (unpackWindows 10 3 5 0x32bc95795ba595b8ab72f2b0156e9240028000), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099821) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 20609917247
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30c00ff0c0f430320cfc8003103cc403c000000f0003c333c03d
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 20737917247
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f4fccc000c40f313f30003c000000f0003c300f0cc
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff0cfc00ff0cfc8f0c3f0cf4333d0c0c8fcc3
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 20929917247
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f4003103cc4f0cc00000f00000f00fccc
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcfcc3003fc33f2f0cf4333d0c0c8f0c3
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 21057917247
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303df30f40f313f3300031f00f403c03c330fc0000000f0003cc000ccc
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f003fc0cc300c0cf0c33f30c33f20000c303200cf7c33d0f0c80c03
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 21249917247
noncomputable def c2679tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc000c4f3cc03f303fcc03f00f0cc00000f00000f0033cc
noncomputable def c2679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fd0cff7f0fd00ff4c3fd303f7c0fdf00f4303dfc0f4f0fd
noncomputable def c2679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2679tll c2679tlr
noncomputable def c2679trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff23c3cffffd0c0c833f2f3ff43ffdfcff40ffd33ff4fffd
noncomputable def c2679trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff3ffcc00ff3cfcc0ff30ffccf0ff
noncomputable def c2679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2679trl c2679trr
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2679t⟩
theorem c2679tll_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tll.values = true := by
  decide +kernel
theorem c2679tlr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tlr.values = true := by
  decide +kernel
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2679tll c2679tlr (by decide +kernel) c2679tll_closed c2679tlr_closed
theorem c2679trl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trl.values = true := by
  decide +kernel
theorem c2679trr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trr.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2679trl c2679trr (by decide +kernel) c2679trl_closed c2679trr_closed
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 21377917247
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f003fc33f20c0f430323c3cc003103cc403c000000f0003c333c03d
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 21505917247
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f4303d303f40f313ff300031f00f40fcc0cf30f3cc03f0000003c00003c03c3303fcc
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0ffccfff33cfccf0f30cfcc0ff30cfcbcffd0c0c80ffd30ff7c3fd33ff43ff2
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 21569917247
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7c0fd000c40f31f00f4f0cc3cf3003c000000f00003f00ffcc
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff03ffcf0f33cfccfff30c0c833f20cff7cffd0fff43ff2
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 21697917247
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff7c03d000c40f310c0f4f3cc03f3003c000000f0003c330ffcc
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff03fccfff3003fc3ff23c3cc303203ff7cffd0cfc8f3f3
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 20485117267
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf310c0f7c0313f330003103cc703c03cf00f00000003000000f00f0cc
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ffccfff3c3800fff03fc33f2ccfc830320fcf73f3dcc0cbc00e
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 20488317267
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da00001226d04800299d6aec29be900000000228100013788a040558053b3c5b56014ecf00558000100000000004020938000100000029bc400abb0a6fa40
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x537975da0014de9dabb000284e2ada29bd749ab68a6f5d2000a00016280028a6f58a015737d1b656d5cdf46d9b4120000e08abb000284e
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099309) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629bc0010000), (unpackWindows 10 3 5 0x1abb15765da0d5b4ab6adab015768240028000), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099309) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 20501117267
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00e003fc303d0c0c833f23c330003100000f00000f000f31
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 20520317267
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5f2a00012279548002b9d00000008a05ebe0a7b6605bd6014f9b00005e222817af82bc71500558057e442af82bc7150055800010000000000402a93800010000002bc4400abe0a7b660
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5f2a015e29d7cc0053dff2af8000ab797cc0057fc67af8000ab3800000578972ade29ed6c8002800058a000a2bc56296f5cf6c7f1e63e000a774055cf6c7f1e5520000e09eb78a7b5b2
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099821) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x53d805700a62bc40010000), (unpackWindows 11 3 5 0xf5f0abe2f985f2af5bcab7adeb0157caa40028000), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099821) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 20523517267
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d0fcf4003103cc4303d3cf00f0cc00000f00000f00fccc
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fc00fff03fc0cffccfcbc03e0c0cb30320cfcbcf3e
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 20533117267
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0cc3f330fcc000000f0003c30003c0
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc33e003fc33f20c0f4333d0c0cbc03e
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
