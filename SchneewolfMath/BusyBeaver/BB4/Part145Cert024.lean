import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2194M : Machine 4 := unpackMachine4 3777836477
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc340f0d0f0333ff00c03000f1cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ccf003cc33330fccc03f333cc8cc3230cc8cfcd33334c3cd300c80c33
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 8897836477
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cd0cc33330c003c733300c0300330000c330300ccc3300c
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033cc03f303fcc03330ccccc0f233334c032333cb3333
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 11457836477
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f303fcc0f3300cc83333033cc03cd003c4c0cd0f3c00030cc0c030f00c030c032
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 15297836477
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff0ccccc032303cb3333003c4330cccc30300c000c33030cc030c0cd
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 23070668477
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0e00fccf203cb0f2f3cb0fdc3c40fdf03003030c0c0c03c7032
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 7742668477
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c333ecccf8c0cf303c8ccf2033f4ccfd300cb303e
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 24449876477
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3fc3f70f103f4c0c00c0c3003c7032
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 25089876477
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fccffd33f7cfdfff70f103f4c0c00c0c3003c70fd
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 2574692477
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x44940000a04a8b8071464ba2e01c5190a8b806f4642a2401c72a2e890071ca8ba2e01bd190a89006fca8000b56bd03000280756a0000156bc6000000000180928a0000600a838000180000a0001032e89006fca8
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa89007553745d0000e51ae89000050f45d0000e4f912500038d501500000e080540ead93e015038e6f240540df9bc945d037e6f240000ead7950000d78ca0512500037950150000ea751740e39bc9
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d4038d5af00de3ab40018000), (unpackWindows 9 3 5 0x5d172a2f7448a89224a45d002a00028000), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 3854692477
noncomputable def c2203tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2001ceea0002cdaf40c000a01cda800004daf18000000000600a838000180828e0000600002800040c
noncomputable def c2203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150000e67400035e3281000039b5e560aa807345c82a001ceea0a8a807345caa2a01cd1700000003281
noncomputable def c2203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725718952) c2203tll c2203tlr
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a2001cd4dea88000050f82a0000143d554000384e015039b60f9154000384e4414000e1391050000382541439deb040540000382555039deb05505000399d015039deb051540e77ac1441439deb055050000382
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169573296541) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x739b5e39b40018000), (unpackWindows 13 3 5 0x4155aa2a54560a855102a20a8291052aa8455002a00028000), c2203t⟩
theorem c2203tll_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tll.values = true := by
  decide +kernel
theorem c2203tlr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tlr.values = true := by
  decide +kernel
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725718952) c2203tll c2203tlr (by decide +kernel) c2203tll_closed c2203tlr_closed
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169573296541) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 8974692477
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc4cf310ff30300c0cf30c0310ffc333f003fc330f0000c330300cfc33ff0
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cfc3f3f000f30f38cfcec033ccffd300c8c3fd03fc4c0fd03ff4c0ce
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 10254692477
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103fc433cccffc0300c0ff3333f003fc330f0000c330300cfc03ff0
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cfc3f3f000f30f38cfcec033cc33233cc8cffd30ff40ffd300c8c0ce
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 15374692477
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d2580002810000000ca0400280756a095a401becb0a890071b2c000156bc600002800040c000000006024b280001802a0e0000600002d5af40c
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2401d56dc0540ead93e44ac000e51a569000058f4496000e3540540000382b496000de540000ead7950150000ea76d2b000393e
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x75ab5e3ab40018000), (unpackWindows 8 3 5 0xb4ac895a5691512b49602a00028000), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 16654692477
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x39b5e54054000399d0000000ca060b80073a2c852001ce8b000035e3281000a01cda80002800040c000b36bd0320b3800018000000000600a838000180000136bc600a880073a2c
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2148000058f2a2001cd6de90a000384e4428000e13970a000384e82e0000163e9058000382015039b60f805400003825c16000e676905800399d5c160000e09105800384e
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169707514269) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x739b5e39b40018000), (unpackWindows 12 3 5 0xa428b85110a429082e05442905ae0b441602a00028000), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169707514269) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 21774692477
noncomputable def c2208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8acdafb2c2a2af6becb2b6abdafb2c000a01cda80002bdaf6a0000b36bda82b6a8000b2c000af6bd0300004daf180000a0001032b63800018000000000600a8380001800000f6bc600002cdaf40c
noncomputable def c2208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5b000399d0150000e67515b000399d0000d7b5e5400000032810000d78ca040000e6d7952a2a01cdb60a8acdaf6d8adab36bdb60a8abdaf6d82a2a01cecb2b6a8073b2cadaaf6bdb62b6a80736d8
noncomputable def c2208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2983607335724) c2208tll c2208tlr
noncomputable def c2208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5b0000382b56c39b5f540540000382015039b5f5515b35ed7d5b56cd7b5f5515b0e6d7d5b56c39aeb040540e6bac1456c39aeb0515b35ebac1b56c002eb0405435ebac1b56cd7aeb0405435ed7d5
noncomputable def c2208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2001cd6deb6800735b72a2136bd6dca883daf5b7ada0f6bd6deb684daf5b7b56c000e13ad5b0e6d83e456c000e1380540e6d83e456cd7b60fad5b35ed83e456c39b60fab68000058f
noncomputable def c2208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22605125694) c2208trl c2208trr
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192658778817) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ce6d7bdaf1cdad7b40018000), (unpackWindows 7 3 5 0x16ad915b56d52a2a02a00028000), c2208t⟩
theorem c2208tll_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tll.values = true := by
  decide +kernel
theorem c2208tlr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tlr.values = true := by
  decide +kernel
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2983607335724) c2208tll c2208tlr (by decide +kernel) c2208tll_closed c2208tlr_closed
theorem c2208trl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208trl.values = true := by
  decide +kernel
theorem c2208trr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208trr.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22605125694) c2208trl c2208trr (by decide +kernel) c2208trl_closed c2208trr_closed
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192658778817) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 23054692477
noncomputable def c2209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8acdb3b2cadab36cecb0a8a8073b2c000b36cda82b6a8000b2cadaa01cecb0002800040c000b36bd032b63800018000000000600a838000180000136bc60000280736a0
noncomputable def c2209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15039b675515b0e6d9d50150000e67515b000399db56c000e67400035e3281000039b5e56b6acdb36d8adaa01cdb60a8acdb36d80000000ca04000366d795
noncomputable def c2209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724373550808) c2209tll c2209tlr
noncomputable def c2209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d5b0e6bac20150d9aeb080540e6bac2456c002eb0ad5b000bac2456c39aeb0ad5b0000382015039b60fad5b366d9d50150d9b675515b366d9d501500000e08054366d83e
noncomputable def c2209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2136cd6deb684db35b7ada0000163ca8800735b7ada001cd6ded5b0e6d84e456cd9b613ad5b000384eb56cd9aeb0915b000384e456c39b613ad5b366d84e
noncomputable def c2209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192715795138) c2209trl c2209trr
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3116819208661) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136cc039cdaf6cda39b40018000), (unpackWindows 7 3 5 0x16ad915b56d52a2a02a00028000), c2209t⟩
theorem c2209tll_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tll.values = true := by
  decide +kernel
theorem c2209tlr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tlr.values = true := by
  decide +kernel
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724373550808) c2209tll c2209tlr (by decide +kernel) c2209tll_closed c2209tlr_closed
theorem c2209trl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209trl.values = true := by
  decide +kernel
theorem c2209trr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209trr.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192715795138) c2209trl c2209trr (by decide +kernel) c2209trl_closed c2209trr_closed
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3116819208661) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 542692477
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33f30cc3c33cf00f0c33c30000c03030cc0c33330
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10f03033cc0ff333ff0ccfc00ff00ffc0300c
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3233ff40032300c8c3fd003f4c0fd333f40ffd
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333f3800030cc0cccce33cc80c0e30338c3ce
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 1182692477
noncomputable def c2211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c0c033300c0ffc333f003fc33ff0cf3c33f30cc3c33c30000c33030cccc033f0
noncomputable def c2211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfd003c43fcccff300ff10cf3330cccf3303f0c0cc33330ccfc3333cc
noncomputable def c2211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c2211tll c2211tlr
noncomputable def c2211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0e33038c30e33fc8ccf230fc8c00e303c8c33233cc8c03203ff4cffd330c80cf2
noncomputable def c2211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cccfce0c0ccccce303380cce30f383c33
noncomputable def c2211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c2211trl c2211trr
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2211t⟩
theorem c2211tll_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tll.values = true := by
  decide +kernel
theorem c2211tlr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tlr.values = true := by
  decide +kernel
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c2211tll c2211tlr (by decide +kernel) c2211tll_closed c2211tlr_closed
theorem c2211trl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trl.values = true := by
  decide +kernel
theorem c2211trr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trr.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c2211trl c2211trr (by decide +kernel) c2211trl_closed c2211trr_closed
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 2606692477
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c400f10cf333ff00c0303fcc03fc033f0ccfc030f0000c33030cc3c03ff0
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc03cc3fe33ffb30cf300c80ffd33ff403fd300f4c0fd30ff4c0fe
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 3886692477
noncomputable def c2213tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cef56a0000b5bd5a80002cdaf40c000b56bd03000280736a0000136bc60000055af18000000000600a8380001808a8e0000600002800040c
noncomputable def c2213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54000399d4454000e67400035e3281000039b5e540005ead7952a235bd6ea22a8d6f5ba88aa201ceea0a88cef5ba88aa33bd6ea00000003281
noncomputable def c2213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723836681128) c2213tll c2213tlr
noncomputable def c2213trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x545ead8be4454000e338054000038254540000e080540e6d8be01517adeb151155eb7ac5015039deb151150e77ac5545439deb155155eb7ac5
noncomputable def c2213trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a8cef555f8aa35bd557ca88cef55372a235bd54de2a8807355f54557ade35a2a8800050f445439de3595150e778d644557ade358a888073537
noncomputable def c2213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746170574) c2213trl c2213trr
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746170781) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17adc73bd6f59dea01cead7cdafbd5a39b40018000), (unpackWindows 7 3 5 0x11544a88aa2a445402a00028000), c2213t⟩
theorem c2213tll_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tll.values = true := by
  decide +kernel
theorem c2213tlr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tlr.values = true := by
  decide +kernel
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723836681128) c2213tll c2213tlr (by decide +kernel) c2213tll_closed c2213tlr_closed
theorem c2213trl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213trl.values = true := by
  decide +kernel
theorem c2213trr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213trr.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746170574) c2213trl c2213trr (by decide +kernel) c2213trl_closed c2213trr_closed
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746170781) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 9006692477
noncomputable def c2214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc330f00f3c33cf0cccc33f30000c33030cf0c030f0
noncomputable def c2214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3d30cf400f103fc4c03d0f03033cc0ffc33ff00c0303fcc
noncomputable def c2214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c2214tll c2214tlr
noncomputable def c2214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf32303f8c032330c8c33230ff40ffd303f4ccfd00ff4cffd
noncomputable def c2214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfcf03f330f30ff8cffecc03f3f0f
noncomputable def c2214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c2214trl c2214trr
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2214t⟩
theorem c2214tll_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tll.values = true := by
  decide +kernel
theorem c2214tlr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tlr.values = true := by
  decide +kernel
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c2214tll c2214tlr (by decide +kernel) c2214tll_closed c2214tlr_closed
theorem c2214trl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214trl.values = true := by
  decide +kernel
theorem c2214trr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214trr.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c2214trl c2214trr (by decide +kernel) c2214trl_closed c2214trr_closed
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 15406692477
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d3580002810000000ca0400280756a09da601becb0a898071b2c000156bc600002800040c000000006026b280001802a0e0000600002d5af40c
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2601d56dc0540ead9be44ec000e71a769800058f44d6000e3540540000382b4d6000de540000ead7950150000ea76d3b00039be
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x75ab5e3ab40018000), (unpackWindows 8 3 5 0xb4ec89da7699513b4d602a00028000), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 16686692477
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x39b5e54054000399d0000000ca062b88073a2c8d2201ce8b000035e3281000a01cda80002800040c000b36bd0322b3800018000000000600a838000180000136bc600a888073a2c
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2348800058f2a2201cd6de91a00038ce4468000e33971a00038ce8ae2000163e9158000382015039b62f805400003825c56000e676915800399d5c560000e0911580038ce
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1174002481565) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x739b5e39b40018000), (unpackWindows 12 3 5 0xa468b8d111a46918ae25446915ae2b445602a00028000), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1174002481565) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 21806692477
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f433cc0ff3000f103fc03ff0000c330300cfc0300c
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff303fcc3ff33ff303f8c3fe03ff4cffd300c8cffe
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 23086692477
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10cf303fcc003c40ff0000c330300cfc0300c
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffcc0ff30ffccffcc3fe03ff4c032303f8cffe
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 574692477
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0cf303fcc003c433f003fc030f0000c330300f3c0300c
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0cc3fe33ff80cc303cf8c0fe03ff4c03200cc8ccfe
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 1214692477
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43fcc003c40ff103fc0300c000c330300cfc033cc
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ff833f303fccc3fe300c80ff2303f80ffe
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 78700477
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf032c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 142700477
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf032c0380fdcfc4ff1ffc70fd
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 206700477
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf032c03b0fd3fc7ff103f4032
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 270700477
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf032c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 398700477
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c303030c0ccc
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f7032c03bff10fc73f13fc40fd
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 462700477
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf032c0380fdcfc4ff1ffc70fd
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 526700477
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf032c03b0fd3fc7ff103f4032
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 718700477
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf032c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 910700477
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c0c303033ccc
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cf032ffc40fdc3f700e
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 1038700477
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf032c0380fdcfc4ff1ffc70fd
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 1102700477
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf032c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 1166700477
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c0c303033ccc
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f2c03b032ffc40fdc3f40f2
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 286700477
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c0c303033ccc
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300f032ffc40fdc3f700e
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 926700477
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cf0fd3fc7ff103f7032
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 110700477
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c303030c0ccc
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f7032c0fbff10fc73f13fc40fd
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 174700477
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0f80fdcfc4ff1ffc70fd
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 238700477
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f032c0f80fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 302700477
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c0c303033ccc
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f032ffc40fdc3f703e
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 430700477
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c700c00c0c300030c0c
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300cb032c0f80fdcfc4ff1ffc70fd
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 494700477
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f030ccc00c0c303033ccc
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fdc0cb03e00f703dcfc4ff1ffc40fd
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 558700477
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0fb0fd3fc7ff103f7032
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 942700477
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30cf0fd3fc7ff103f7032
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1070700477
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c0c3030330cc
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c803ec0f80fdcfc4ff1ffc70fd
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1134700477
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf032c0f80fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 78708477
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 142708477
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f2c3f70320fc8ff2
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 206708477
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f200cb0320fc8ff2
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 270708477
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 398708477
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c303030c0ccc
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f203f70fdc0cb3f2
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 462708477
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f2c3f70320fc8ff2
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 526708477
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f200cb0320fc8ff2
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 718708477
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 910708477
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cfff20fcb3f23fcb00e
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 1038708477
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7ccc03c70f1c3c0c0c00c0c3003c0ccc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffcb00ec0c83f2ffc40fdc3f73f2
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 1102708477
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 1166708477
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff2c03b3f203cb0f20fc8ff2
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 94708477
noncomputable def c2257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c303030c0ccc
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff2c038c030fcb3f203f70fdc0c8ff2
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2257t⟩
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 158708477
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300cff2c0c83f2cfcbff2
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 222708477
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300cff2c0c83f2cfcbff2
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 286708477
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300fff20fcb3f23fcb00e
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 414708477
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f1c030c0c00c0c300033c0c
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff2c038c030fcb3f2c3f4032c0c8ff2
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 478708477
noncomputable def c2262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc3c3333cf00c0303c0c0ccc33330000c33030cf0c330f0
noncomputable def c2262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f43c3d303f40cfd003c4003d3f330f3cc030c4303d
noncomputable def c2262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c2262tll c2262tlr
noncomputable def c2262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ef30383ff23003bc00e003c803f2300c8cc3230cc833f2
noncomputable def c2262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0c3c033f00c0303f33383003f0c3800cef0338f003
noncomputable def c2262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c2262trl c2262trr
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c2262t⟩
theorem c2262tll_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tll.values = true := by
  decide +kernel
theorem c2262tlr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tlr.values = true := by
  decide +kernel
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c2262tll c2262tlr (by decide +kernel) c2262tll_closed c2262tlr_closed
theorem c2262trl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262trl.values = true := by
  decide +kernel
theorem c2262trr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262trr.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c2262trl c2262trr (by decide +kernel) c2262trl_closed c2262trr_closed
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 926708477
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30ccff2c0c83f2cfcbff2
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 1054708477
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c330f0cc003c4300c000c33030003c000cc
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc00330c0ccc00e300c833f20003bc00e
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 1118708477
noncomputable def c2265tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c2265tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cccfc3030cccc333330c0f0333c0c0cc303f0c
noncomputable def c2265tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c2265tlll c2265tllr
noncomputable def c2265tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f1033c400fd3cf333fcccf330fcccccf30ffcc
noncomputable def c2265tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3230ff4cffd300c83cfdcc3f40cfd333f73cfd
noncomputable def c2265tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2265tlrl c2265tlrr
noncomputable def c2265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c2265tll c2265tlr
noncomputable def c2265trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcb33f233fc83ff200fc8c3f233cc8c0f2333c833f2
noncomputable def c2265trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ce33c3bcf0e30338c30ef0038cc0ef303bc30e
noncomputable def c2265trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2265trll c2265trlr
noncomputable def c2265trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033f3f383033cc0cfc3cef333803ce30f38cfce
noncomputable def c2265trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303ccc3f33cfccf3333cf0ccfc330ccccf333
noncomputable def c2265trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2265trrl c2265trrr
noncomputable def c2265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2265trl c2265trr
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c2265t⟩
theorem c2265tlll_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tlll.values = true := by
  decide +kernel
theorem c2265tllr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tllr.values = true := by
  decide +kernel
theorem c2265tll_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c2265tlll c2265tllr (by decide +kernel) c2265tlll_closed c2265tllr_closed
theorem c2265tlrl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tlrl.values = true := by
  decide +kernel
theorem c2265tlrr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tlrr.values = true := by
  decide +kernel
theorem c2265tlr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2265tlrl c2265tlrr (by decide +kernel) c2265tlrl_closed c2265tlrr_closed
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c2265tll c2265tlr (by decide +kernel) c2265tll_closed c2265tlr_closed
theorem c2265trll_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265trll.values = true := by
  decide +kernel
theorem c2265trlr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265trlr.values = true := by
  decide +kernel
theorem c2265trl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2265trll c2265trlr (by decide +kernel) c2265trll_closed c2265trlr_closed
theorem c2265trrl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265trrl.values = true := by
  decide +kernel
theorem c2265trrr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265trrr.values = true := by
  decide +kernel
theorem c2265trr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2265trrl c2265trrr (by decide +kernel) c2265trrl_closed c2265trrr_closed
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2265trl c2265trr (by decide +kernel) c2265trl_closed c2265trr_closed
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 110708477
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc03c70f13033c0c00c303030c0ccc
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f203f70fdc0cb3f2
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 174708477
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f2c3f70320fc8ff2
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 238708477
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fff2c0fb3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 302708477
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fff20fcb3f23fcb03e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 430708477
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c700c00c0c300030c0c
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c3f4032c0cb3f2
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 494708477
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403df030ccc00c0c303033ccc
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 558708477
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff2c0c83f2cfcbff2
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 942708477
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30ccff2c0c83f2cfcbff2
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 1070708477
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c0c3030330cc
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ffc803ec0fb3f2c3f70320fc8ff2
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 1134708477
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfff2c0fb3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 126708477
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c4c0c00c0c30c030ccc
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3ffcb03e330f3f200cb0320fc8ff2
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 190708477
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703df030ccc00c0c303033ccc
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fff2c0f8cc30fcb3f2c0c8cf2f3c8ff2
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 254708477
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f03e330cff2c0c83f2cfcbff2
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 446708477
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7f0c3333ccc0c3330c00c0c303030f0c
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
