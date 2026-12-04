import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c583M : Machine 4 := unpackMachine4 6209588447
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c730cc000c4c031cc030330c000003000cc00030cc
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c3c0333003cf00f30030830c230fc4003d300f730c2
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 8769588447
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c40031300c4330ccc0333c0cccc3330c0cf00333000300000000c00330000f0033cc0
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30f00ccc030f0f30830c2cc30b3cc230cf4c03d330f4ccf1303c40cf1000f400c2
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 11329588447
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03330c0cf300300c0f0033c00000003000cc0033300
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c331003c4c0f1000c4c031cf030330cccc30cc31
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00b3002030083c0230cf40002000f4c03d330f43002
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c000f3003c030fcf30800330c30b30c20f3080333
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 12609588447
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300c0f03333c0cc3033cc00c0333c00ccc0330000000030000f0033f00
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303c4c331300c4cc3133cc730cccf3303f0c0cc33330ccfc300031
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c20f30800c2003f4c0fd0c308cc3d30cf4003d333c4c3f1300f4cf3d
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3ccf0f03ccc030f30c3c3c33cf0cf33c200f0833c2030cc0333
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 15169588447
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1000c4330cccc30c031cf30330c00f30330000000030000c303300c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cff3cc2033083cc200ccc00c20c308033d000f4c03d30cf730c2
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 16449588447
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c4f0f1fc3c430f1f00c4c0f1cc3c40031fc030330ccc03000000c00330003c030c031
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fcccfcf33ff0cfc033f30cfc333ffc30b30c23c30800c2300f7c03d0c3080333
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 17729588447
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c40031300c7300c000003000cc000330c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfc033300cfc30c2000f4c03d0030b30c2
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 19009588447
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc730ccccf333fcccc030330c000003000cc0003f0c
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4c0fd00ff4c3fd33fc4003d303c40cf130fc4c03d
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3fc2cff0803330cf0b33c20030830c2cc3080fc2
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc3ff3cc3cc33f3ccfcf3ff3
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 21569588447
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c0f1000c4330cccc30c031cf3000cc00f30330000000030000c303300c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33fcf3080cc20f30803330c308c33d00308c03d333c4003d00cf730c2
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 22849588447
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x359b00006a90000002a65405d0153c9900013324a05ef78a70e5400000008a0799b0000689015e29c3951fcc8002b4c2eb2002ad300028000508000000004033668000100000aa99b490af78a70e54
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2bf829c2b9defe0a70ae70000a99920cbac805385a7f32014e16805d0a70ae77bdf3855fc4057ce157f12bdf3855fc5efe0053cc1e66c000a6d4afe0053cc1000b3855fa40000153302
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3683739773365) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x54c0298a700014a9980010000), (unpackWindows 12 3 5 0x7bf857f005d3f992eb3ccdb59b3def2bde02bc0028000), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3683739773365) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 24129588447
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c40031300c4c0f1cc030330c000003000cc003330c
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cff3cc200ccc033fcc3080cc2300f400c20c3083cc2
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 25409588447
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3333ccccfc3030cccc330330cccc333000000003000cc0303f0c
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4c33d30fc4cff1000f40cf1333c4c031cff300031303c403f1
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0b33c2cc3083cc2cf308cffd0030803fd303f4ccfd30ff430c2
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cff3cf300cfcc33f03ccc0cf30ff0b3fc200ccc3cf3
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1089588467
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f100f4c0c0000c003c00f0c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc3c2cc080c2c30b3c2
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 4929588487
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400313c3c4330c000003000fc030f0cc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003c0333303cc00c20cfc4003dc000bc033
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 17729588487
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f00fc00c2000f7300200ccc0031033c4330c0000030003c33033f1
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1127988567
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c0c3c30f000000c00f003f00
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333030803e03f8c3d3cc40f100f4f3d
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 1092788627
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cc000f0c3c3c03f000000c00f000cc0
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cf40c20338c3d00c40f100f433d
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 1095988627
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3cc030f0f000000c00f003f00
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0c2033833d03c403d30f4f3d
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1099188627
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4c3c3cf00313c03f000000c00f003cc0
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc30e03380330c080c230f4f3d000800e
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 1108788627
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3f00f3003000000c00f000f00
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0c20338c3d00c40f100f4f3d
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 1111988627
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cf40c20338c3d0cc40f100f433d
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 1115188627
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c3c3cf0f000000c00f003f00
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce00cc30200f4c3d3cf40c2
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1118388627
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0c20338c3d03c403d3cf4f3cf300c3c3c000003003c00fc00031
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 1124788627
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0c203f8c3d03c403d3cf4f3cf300c3c3c000003003c00fc00031
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1127988627
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0c203f8c3d03c403d3cf4f3cf300c3c3c000003003c00fc00031
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1140788627
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f3cc00f00fc03c03f000000c00f000cc0
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3d03080fe00f4c3d00c433103c433d
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1143988627
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cc0ff00f000000c00f003f00
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc00c7cfc3cf3f3c33f0ffc
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4f3d00f4c3df0f7f3d
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfe0f080fe33f83fe
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1147188627
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c203f8f3d03c403d30f40c2
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1092788647
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11324a05ce98000689bd5c000a710b7a800a9c400000008a04002aa26ba4739c000a712b36800010000000000401d368000100000a0001422ae700029c4
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dea0145d380002a26483739c0145d3aae7005174ebd5c0145d3aae980028b5bd66000a2d6f5980006a90000002a25405b8151a9973a6000a2d40000151302
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2948897703561) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1510014a8980010000), (unpackWindows 10 3 5 0x5b96f5bd67574dce9deaeab9ce7380028000), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2948897703561) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1099188647
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c40cf1fc0c430f13c3c7f03c0ccf3f0000000030003c0f00031
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc03333c33bf0ce300ccc00ef003b00023c0f7f03d0030830ce
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1108788647
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc7c313cf3c3c0cf3f3cf300f00fc03c000000c000c00c3c
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0ccc0cefcf40c23338c3df0f7cf103c4cf100f4f3d
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1111988647
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4331fcf3c3c3cf0031f303f003303c000000c003c00c3c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0ccc0cefcf40c2333bc3d0cf403d03c7cf130f4f3d
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1115188647
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cf100f7f31fcf0031f0c40f1
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c615tll c615tlr
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcce00cc0ce3c3bf0e333bc0e0038c0e0c08f3dfcf4002030830e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 1124788647
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7c31f0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f833303080fe33fbc3d3cf403d03c7cf130f7f3d
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 1127988647
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7c31f0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f833303080fe33fbc3d3cf403d03c7cf130f7f3d
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 1140788647
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc00c7c31f3f03fcf0f0f3cfcf0ffc
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d03c7cf1ffc7c3d
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfe3ff7ffd030bcfe
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1143988647
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c3c03f000000c00f003cc0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7ffc33f3cfc3ff0031
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf7cfd0ff7c3dffc403d30f4f3d
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffefff8cfe03083c203fbcfe
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1147188647
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cc0ff00f000000c00f003f00
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc7ffc3cf3f3cf3f0031
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7f3df3f7c3dffc403d30f4f3d
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfe0f080fe33f83fe
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 3649588667
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a0652b8002ac42bae002ab10002aa26da400000000402eeb8000100000a0001421d2b8002ac4
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74a40146fc40570151be12ba40146fc5d7700028dd0000002a255d770000bb195dc0002ec657700028dd
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72127105) c621tll c621tlr
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaa8e1dbdd290a3c95f94a428f257c0570a3c95f74ae0031d5e52b800c7572ba428f257c0002a2648374ae01478ea52b8051e3a75ea00018a8000015130295ea000182805d8151c1a2bae01478e8aeb800c757
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553626827761) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa880510014a8980010000), (unpackWindows 11 3 5 0x1295dd2b95d794a4e948ae94aee75dc02b80028000), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72127105) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553626827761) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 4929588667
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00b30200f40fdc008f3c00c4f000000c0030f00f1
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cc330cccf330f0b3c2030b0c2f30bfc2
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 8769588667
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf003103c403c0000c003c00c3c
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0ccc00f303c0c2f008f02fc0bcc2
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 10049588667
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f030bc02fc0bcc203c4f3c00c4f000000c0030f003d
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 12609588667
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303c033fc080c2f308333
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 17729588667
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f030bc02fc0bcc203c4f3c00c4f000000c0030f003d
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 22849588667
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f100f4c3c0000c003c00f3c
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc3c2fc080c2f30bfc2
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1095988687
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f100f40fd30f0f3c0000c003c00031
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3cc3ce3ff40c20f0bc33
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1099188687
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x830200f4cfd3ff4f3c00c4f000000c0030f00f1
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcfc330ccff3303383ce0f0800e0c38033
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1108788687
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf003103c4f000000c000c00c3c
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333ff40c20f38333
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1111988687
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c43313300fc00000c003c00c3c
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf303083ce0cf4cfd3ff7c33
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1115188687
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c40f100f4c3c0000c003c00f3c
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3cc0330c080c20f3bc33
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1118388687
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333ff40c20f38333
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1127988687
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333ff40c20ff8333
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1140788687
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4c3c3cf003133003c00000c003c00fc0
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf303083fe0cf4cfd3ff7c33
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1147188687
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c40f100f4c3c0000c003c00f3c
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc3303083c20ff8333
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 94708427
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf300c0c03030c033033003c00c000003000f003f00
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c33d3cf40f23cc403d00c4c310cc4c3d
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 158708427
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0cc3d03c403d03c8c0c00c4c000003000f000c31
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 222708427
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33830300f4c3d03c8c0c00c4c000003000f000c31
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 414708427
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf40f2033803d00c4c313cc4c3d
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 478708427
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf40f2033803d00c4c313cc4c3d
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 542708427
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c03203c80ce00f4c3d00c4c313cc4f3d
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 606708427
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0f2033800300f4c3d00c4c313cc4f3d
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 734708427
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc03033f00c300cc0f00330000030003000f00
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3d03c80ce00f4c3d00c4c313cc433d
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1054708427
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf300c0c03030c033033003c00c000003000f003f00
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc33d3cf40f23cc403d00c4c310cc4c3d
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1118708427
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3d03c80ce03c403d00c4c313cc4c3d
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1182708427
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f00c303cc0f00330000030003000f00
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cf40f2033803d00c4c313cc4c3d
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1246708427
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff00c0cc303cc0cf033003c00c000003000f003f00
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f2033833300f4c3d00c4c313cc4f3d
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 126708427
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c330f4c3100f40f2033000c3030c000003000f000031
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 254708427
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c300f4c3d03c8c0c00c4c000003000f000c31
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 446708427
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0cf00f00fc030c0f00030000030003003300
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d3cf40f230c4f313030f0c00c403d
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 510708427
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc0ff03cc0c300cc0cf033003c00c000003000f003f00
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c30cf4f3d03c8f3100f4c313c300310cc4c3d
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 574708427
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc0ff03cc0c300cc0cf033003c00c000003000f003f00
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c33cf433203c803d30f4c313c300313cc433d
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 638708427
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff00c0cc303cc0cf033003c00c000003000f003f00
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030f0c0f203f800300f4c3d00c4c313cc4f3d
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 830708427
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe3ff4c3d33f40f230c4c0c00c4c000003000f00003d
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1086708427
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c03f03cc0c300cc00f033003c00c000003000f003f00
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccf3d30f433d03c83313cc40313030f0c30c403d
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1150708427
noncomputable def c657tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd628a9df51007a2a77d44d3e8a9df5134f6aa77d44d62800014a0076aa77d44d61aa9df51007a0000528d3da00014a35868000528000b19df4900000000100000a0001420002aa77d2401da00014a34fa0000528
noncomputable def c657tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ba7cef1a4c000f3bc6930ba7cef1a4c6eb0002a9329a7800aa4c2eb0002a9329ac000aa4c2e9e002a93358a4677d44000e002a93007a4677d44d3db19df513586c677d44d3e919df511ba7800aa4c
noncomputable def c657tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31883492676) c657tlll c657tllr
noncomputable def c657tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d3578cf1730dd5e33c5c3d3578cf170edd5e33c5cc534054f17005d5e33c5c7b7578cf170f4d0153c5c7b74054f1730dd0153c5c0174054f170bac4ef1a4c6eb13bc69329ac4ef1a4c3b74054f171f4d0153c5c
noncomputable def c657tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29a7cef19b52e9f3bc66d5ba7cef19b5a6b0002a6d4bac000a9b56eb0002a6d4003cef19b56e9e002a6d4003800a9b52e9e002a6d4000000a99500000008a040004ee928100013bc66569a7800a9b5
noncomputable def c657tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3388022668380) c657tlrl c657tlrr
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862544263756) c657tll c657tlr
noncomputable def c657trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6b13bc5b44bac4ef16d16eb13bc5b45ba7cef16d1000f3bc5b44ba7cef16d1a69f3bc5b45bac000a6d1a69e0029b44bac000a6d12e9e0029b45bac4ef19b5a6b13bc66d4003800a6d16e9e0029b469ac000a6d1
noncomputable def c657trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf4d5e33bbe7b7578ceefb0dd5e33bbe017578ceef9f4d0153bbec534054eef8edd5e33bbec374054eef8edd0153bbe7b74054eef80005e33b9e000178cce080000153b9e0174054eef8f4d0153bbe
noncomputable def c657trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1389442) c657trll c657trlr
noncomputable def c657trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x314d5e337e23d3578cdf89f4d5e337e27b7578cdf8805d5e337e23b7578cdf8b0dd5e337e27d34054df8b0dd01537e23d34054df88edd01537e2c53578ceef805d01537e27b74054df8b14d01537e2
noncomputable def c657trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x358a46778eb01e919de3af4fa46778ebd3db19de3ac002c6778eb01db19de3af586c6778ebd3e8a9de3af586aa778eb01e8a9de3ac076aa778eb000119dd20c002aa778ebd3daa9de3af58a2a778eb
noncomputable def c657trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44528771) c657trrl c657trrr
noncomputable def c657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2151072086974) c657trl c657trr
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 802167921077) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x119dd53bde3302a73bc40050000), (unpackWindows 22 3 5 0x314d3e9a3d3586e9edd1dba01754d61bac1758d629a7d007a534f6e9e5d3f586e9ed01da001c0028000), c657t⟩
theorem c657tlll_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tlll.values = true := by
  decide +kernel
theorem c657tllr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tllr.values = true := by
  decide +kernel
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31883492676) c657tlll c657tllr (by decide +kernel) c657tlll_closed c657tllr_closed
theorem c657tlrl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tlrl.values = true := by
  decide +kernel
theorem c657tlrr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tlrr.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3388022668380) c657tlrl c657tlrr (by decide +kernel) c657tlrl_closed c657tlrr_closed
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862544263756) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657trll_closed : every (GhostNGram.checkLocal c657M c657S 2) c657trll.values = true := by
  decide +kernel
theorem c657trlr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657trlr.values = true := by
  decide +kernel
theorem c657trl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1389442) c657trll c657trlr (by decide +kernel) c657trll_closed c657trlr_closed
theorem c657trrl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657trrl.values = true := by
  decide +kernel
theorem c657trrr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657trrr.values = true := by
  decide +kernel
theorem c657trr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44528771) c657trrl c657trrr (by decide +kernel) c657trrl_closed c657trrr_closed
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2151072086974) c657trl c657trr (by decide +kernel) c657trl_closed c657trr_closed
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 802167921077) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1214708427
noncomputable def c658tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x358a00005283e9f78df513586800052801e800014a34fa0000528000ea9df4900768000528000000004000028000508000f78df4934f68000528
noncomputable def c658tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31ac2a77d44000e002a9331a7aa77d443eb0a9df511fac2a77d44c6b178df510fa7aa77d44c69f78df510fac5e37d447eb178df511fa7aa77d44
noncomputable def c658tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2175365512516) c658tlll c658tllr
noncomputable def c658tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34fd4ef1c5cd6353bc71734fd46f1c5cd6351bc717007d4ef1c5c7eb0002a9331ac000aa4c7e9e002a9331a7800aa4c3eb0002a93007d46f1c5c
noncomputable def c658tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fac000a9b5c6b0002a6d5fa7800a9b5c69e002a6d4fac000a9b50000002a654003800a9b5d3f4054f17358d0153c5c00000008a04fa7800a9b5
noncomputable def c658tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33555823708) c658tlrl c658tlrr
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1075755133516) c658tll c658tlr
noncomputable def c658trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46f1b9e00013bc6e7800046e938200013ba4e0800001533823eb00029b45fac000a6d13e9e0029b45fa7800a6d1c69e0029b471ac000a6d1
noncomputable def c658trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7d46f17e2d3f51bc5f8807d0153bbed3f4054eefb58d0153bbe01f53bc6efb4fd4ef1bbe01f51bc6efb4fd46f1bbed6351bc6efb58d4ef1bbe
noncomputable def c658trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1391518) c658trll c658trlr
noncomputable def c658trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfa7de378eb7e9f78de3ac0005e374830000a9dd20c003de378eb01f4054df8b4fd01537e201f53bc5f8b4fd4ef17e2d6353bc5f8b58d01537e2
noncomputable def c658trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc6b0a9de3af1a7aa778eb3eb0a9de3adfac2a778eb000ea9de3acfa7aa778eb3eb178de3adfac5e378ebc6b178de3adfa7aa778eb
noncomputable def c658trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3412316092651) c658trrl c658trrr
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3680056055778) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939566801) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa9def1b81539de31bc40050000), (unpackWindows 11 3 5 0x1ac6b4fd00fac6b0fd60fac634f7e9e7d3c0038000), c658t⟩
theorem c658tlll_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlll.values = true := by
  decide +kernel
theorem c658tllr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tllr.values = true := by
  decide +kernel
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2175365512516) c658tlll c658tllr (by decide +kernel) c658tlll_closed c658tllr_closed
theorem c658tlrl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlrl.values = true := by
  decide +kernel
theorem c658tlrr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlrr.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33555823708) c658tlrl c658tlrr (by decide +kernel) c658tlrl_closed c658tlrr_closed
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1075755133516) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trll_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trll.values = true := by
  decide +kernel
theorem c658trlr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trlr.values = true := by
  decide +kernel
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1391518) c658trll c658trlr (by decide +kernel) c658trll_closed c658trlr_closed
theorem c658trrl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trrl.values = true := by
  decide +kernel
theorem c658trrr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trrr.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3412316092651) c658trrl c658trrr (by decide +kernel) c658trrl_closed c658trrr_closed
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3680056055778) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939566801) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1278708427
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f300f4c3d03c8c0c00c4c000003000f000c31
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1908447
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0f40f2c3c8031c0c4c0c0000c00f03003d
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1908467
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2c0f7032c3c8031c0c4c0c0000c00f03003d
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 65908487
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c00f0f2c0f40f233c8031c0c4c0c0000c00f03003d
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 129908487
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c00f0f2c0f40f233c8031c0c4c0c0000c00f03003d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 193908487
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cb003c3c803203c8cf200f4031c0c4c0c0000c00f03303d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 385908487
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300300f40f230300003000031
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 469108487
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c0c00f000000c00f003f00
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3033b003cc0cf3d3cc403d30f40f2
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 472308487
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7cc03030f0c3c03f000000c00f000cc0
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f3030cf4f3d3cc403d30f40f2
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 475508487
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7cc03030f0c3c03f000000c00f000cc0
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f3033cf433200f4c3d0cf40f2
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 478708487
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c3c300313c03f000000c00f003cc0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00c303cc0c0f200f4c3d3cf40ce
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 501108487
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c00c7fc00f00fc03033f003303c000000c003c03cc0
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c303fb003cc0c33d3cf403d0cc4f3130f40f2
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 510708487
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4c0c3f03fc03c33f003303c000000c003c03cc0
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3c00f303c30cf3d03c8c3d3cc403d0cf40fe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 533108487
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c0c00f000000c00f003f00
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3033b003cc0cf3230f4f3d30c80f2
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 536308487
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7cc03030f0c3c03f000000c00f000cc0
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f30330c8f3230f433d3cf40f2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 539508487
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3100f7cc03030f0c3c03f000000c00f000cc0
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f3030cc8f320cf4f3d30c80f2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
