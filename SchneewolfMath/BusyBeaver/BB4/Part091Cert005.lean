import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c581M : Machine 4 := unpackMachine4 21822064637
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9e6e95b66900ec8069bac038e95b6691d9b80039a49e6e000e691d9ba56d9a4cde60000e30002000038c71e60000e30f338000180000000006000438000180bcce00006000e380039a4
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22da9ac0001c01a4f53379b52bcb4001cd4af2d1c79b52bcb4000801a6b000070d2bcb471e634af2d0f3cada9bacbcf201a6eb00ecada9bacbcf2b6a6eb33798d2bcb4
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047032929196) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a60480002da983a71e695b5394000256d739001c95b5397379a56d4e571e6000d27400035357110008000d27400035302010000000c8040000d30201000034d5c47379800349d
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3cb52b6dfbcf2d4adb7ef3c8d2b6df03b234adb7cf3c8d2b6df03b2d4adb7e79bada95ce001c34ada7c0e3ada95ce766e01a573a79b80695ce766eb6a5738007352b69f
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61069497806) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1926927316) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95b5a958d2b5b5201a40018000), (unpackWindows 11 3 5 0x179e4f3c81d99e6eecdf379b8f3001c071c0020000), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047032929196) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61069497806) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1926927316) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 23102064637
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x337c8069bac71f295b6eb2f9b80039a4038e000e690f9b80039a471f201a6eb0002000038c71e60000e30f338000180000000006000438000180bcce0000603379800038c
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x700693d4001c95b4f50002256dac0be6eb6af2d00020069ac00008d5b6b02f9b8d2bcb4038eb6af2d00e38d2bcb471f2d5b6eb337cb56dbac3e6e34af2d0f9badabcb4
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538152774572) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe380695ce3e6e01a5738000256d83acde6000d27400000698120000d5b60e80002db57110008000d2740002db02010000000c8040000d30201000034d5c45c79800349d
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x71f2b6adb7f37cadab6df001cb6ada7dc7c8d2b6dfcdf234adb7cf9bb56d5e6be6ed5b579af9ba56d5e6038e95b5798f9ba56d5e6038ed5b57980070d2b69f
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271557551566) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1935070164) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5b52b6adab1a5601a40018000), (unpackWindows 10 3 5 0x337cb8f9be6e7cdf379b8f3001c071c0020000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538152774572) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271557551566) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1935070164) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 68784637
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303c3c0f0c3f0000f0303cfc0c003f0000c030303c0c303f0
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04c3fc0030700c1cc3f003fcc03f0c0fc0c3f303fc
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f0b30fd3c3f403c2003f700fd33f043fc1cff0430fd
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f0f0333c0c3f030cf3b33ce00f3b03ce30f380f03
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 75184637
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc30fc0003c3c0f003f0000c03030fc0c303f0
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc103f070fc133f0400c100ff303fc30ff300c1
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cec0f08c3c2c00380002003f700fd3c3f403c2
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0ccf030fc0c0f03ccf380003c000f0f03
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 84784637
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c3fc3ff000f3c3c
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f4ffc33f3cfc0ff3ffc
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff383c20ff4ffdfff43ce
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 87984637
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3ce3f3bfce0338ccefff40c20f0bcce
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 91184637
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3020f08ffdfff400233f7cfd03043c103f43fd
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfceff380033c3bf0e303bc0e0c383ce
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 100784637
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 103984637
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f000f3c3000c0c3003c0c3c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83030f083fe3ffbcfd3ff40fd03043c133f7ffd
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 116784637
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 119984637
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f000f3c3000c0c3003c0c3c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0c3fefff43c23ffbcfd0ff40fd03043c133f4ffd
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 123184637
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 132784637
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 135984637
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 139184637
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f0000100304003c000c030303c0c0303c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03ce0000c000e0c3f4000200f0800ce
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 148784637
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff383c20ff4ffdfff43ce
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 151984637
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3ce3f3bfce0338ccefff40c20f0bcce
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 155184637
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20c083fd3ff7ffd03f4cfd0c040c10f07cfd
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c3ce3f3bfce0c38f0e0038c0ef03bf0e
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 158384637
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 164784637
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe33f7cfd03043c103f43c2
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 167984637
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffef3f4ffd0f040fd33f7ffd
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 180784637
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 183984637
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83030f083fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 187184637
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe33f7cfd03043c103f43c2
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1537584637
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f080f0300f0c00c1000c03030000f000fd
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 2817584637
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c30f083030f0c3fd00f40fd000403030c003c03040c2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 7937584637
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c30ff43c20c0c3c3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 385584637
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0830303040fd0ff4ff000f0f3000c0c3033c033c
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 449584637
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0830303f400103043fd00f0cf03fc033000c0c303cc033c
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 772784637
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fccc0f000fcc03f0003c000c030303c0c0303c
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7f3c1003f733c10030700c10cf04f3c1
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3803cec0f38c3c2cc3f403c2c0f0bc3c2
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf3303ccf0f3333ccc3f33
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 775984637
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f4f3c10030433c1fcf07303c303f0f030000c03030000f3c0fc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff3303ccc3f33cfccc03ce30f38c3c2cc3f403c2f0f0bc3ce
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 788784637
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e5ae8d8026cd746bb136ae5ae5c4b556dcb72e136a8dae5c4001236ba36136a800058c026c000ead2d55800018000000000600045800018000080001632d55806dcb8
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4766483000036c920c09b006d7560000e8ecc08000006d912026cdcb5d5936a8db96ad4dab96e5ab400200036ad0012e8eec6400035d1da54daa000dab4004806db49
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d1de5b91b72d7472d70dae6e5a01b40018000), (unpackWindows 5 3 5 0x1364daa00240020000), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 798384637
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c0fc0030433c1000f3303c000c030303c0c0c0fc
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0f330fccf3f3300f38c3ce0c3f730fd00f0bc3ce
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 804784637
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f000c1cc3f0c0fc0c3f0f0fc3c0f0003ccc0f0f030000c03030fc0c3f03c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03ccf33fe30ff833fe3cffbf0fd00f0b30fd003f430fd3c3f403fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 807984637
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3300ff8c3fecc3f400fd0c3f403c200307303c303f0f030000c03030000f033c1
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 820784637
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c0003bbc4e2e00016317bb800058c6eee00016337758000180000000006000458000180c5d60000600002000058c
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31758df16ec6b5a01bf71138b8df15cc001237c6782eb6806fdc45b76000eef1add8003bbcc5d601bf7116d6806fdc4
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211964464060) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bb80037ad0000f8cfa9400200037ad4e2e000deb400000032015b5a37c5bb1ad68df16ec0270f8cefd0004c67dc19
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdf44835b7601be379add806f8de00013e9920c09c006f8de001201bf144000467d302000001be84aebd806f8de
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757534125) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3210100020972) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x233ebe331be201bc0018000), (unpackWindows 14 3 5 0x1addadbbbaf604e1bbbaf774e2ed6b56d6dd6dc5d600240020000), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211964464060) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757534125) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3210100020972) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 8513584637
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0833333080fd0ff43c20cf0ff000f0f3000c0c3033c00c1
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 9793584637
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc20ccccc203040fd0ff43c2
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 22593584637
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f0833333080fd0ff43c20cf0ff000f0f3000c0c3033c00c1
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 3457584637
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030700c130307003c000c03030000f000c1
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0b03c230f0bf0c2003f700fd3c30803c2
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccff33ffccc3f33c3ccccf33f3ccf3f33
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ff30f3c33f330f3cfcff3f30cc3cf30f
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1028784637
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c8800048c00080001232298800048c4b22000123191480001800000000060004480001804c5200006000002dc7180
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x226a01ae6e18c600038ac011835ce2b08c600038ac011235baa7191480038ac8a58000e2b12c600038ac
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 584873100) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11235cd7552c880035a56322000d69629880035a50000000c80400038e32010008000d6948c880035a5
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35b8e0d2c6006b646631801ad91a296006b6460008b9ad899914806b646011801ad9188c6006b646
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 440082) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 603577562316) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6b98d6e00d6b71c0018000), (unpackWindows 13 3 5 0x31914b224646298b18c4b184632296008c645202240020000), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 584873100) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 440082) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 603577562316) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1031984637
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f000c10c0f03f3c003f0f3f03ffc0f030000c03030033c0003c
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce03ccc03c203f0803ce00ff40ffd003f430fd033f43ffd
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1035184637
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c1003f0303c0fcf00cfc3ffc00cf03cfc0f030000c03030003c0003c
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc03ce003380cce03f380fc20003800020c3f43ffd00f080f0e
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1044784637
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfceff383c20ff4ffdfff43ce
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1047984637
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3ce3f3bfce0338ccefff40c20f0bcce
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1051184637
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bffd0008302f3f43fd0f040fd33f4ffd
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfceff380333c3bf0e303bc0e0c383ce
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1054384637
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0003c0c0f03f3c033c0f3f0000c030303c0c0fff0
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300f0803ce03f3830fd0030403c1003f43ffd
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1060784637
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1063984637
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1076784637
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1079984637
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1083184637
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1089584637
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0833303040fd0ff4ff000f0f3000c0c3033c033c
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1310704637
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00fc833ce003f400c103f04f0fd0c3f0003c3c0f3f030000c0303000fc003fc
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 3870704637
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380f0f003f4f0fd00fc8f03c0c3f3f030000c03030000f000c1
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 7710704637
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03c030f3fff0ffcc3f3f0000f03c30ff0c3f030000c03030030c03f30
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03c3c03f23f3f4fffd0cf3800fd3c3f43cfc3fcf030fc003040cfd
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 10270704637
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0003c3c0f0ff3c0fcc3f3f0000c03030fc0c3fff0
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03f20cf383fce033f4fffd0030400fd3c3f40c32
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 14110704637
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a01aeec0f37aef9bb03cde01aeec133480039ac0022000e6b1337806bbb004660001230002000048c9a66000123133480001800000000060004480001808cd20000600f3480039ac
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd235de790003df379e4000e35de790079e6f94dc9a679be5370f348d779e401e6bbe5370079806b4dc9a6601ad371337e6f9bb0002abbe6ec0f37e6f9bb0002b9be6ec2699aef94dc
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320617483184) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19be4e08000006b89200017cdf356699df37cbd000035df3540002ef93829a6635df2f411980035a501e635df2f400200035a54cd37cde79000000032019a66000d694079df37cbd
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9a677cb1e9c0000d6cac79a6635b1e9c0005f2ca9f01e635b1e9c079df2c7a73cd39be5939334aef964e000f9be5938003aef964e4cd201ad938008806b64e3cd2bbe5939334e6f964e
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044885452366) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044984855012) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be577cdf371aee01ac0018000), (unpackWindows 9 3 5 0x2339a6603cc008a6693cd2001c0020000), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320617483184) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044885452366) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044984855012) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 16670704637
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4f0fd3c3f3f0fc00304f03cfc0f3f030000c03030000f030fc
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff3ce03cfc3f3ffcfc833ce00fc833f23cfc8f3ce
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1342704637
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe03f3cf0fd0030400fd00fc8f03c0c3f3f030000c03030000f003fc
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 2622704637
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd0030400fd3cff3f0fc0cff3f3fc0c3f0f03cfc0f3f030000c03030000f0f0fc
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcffcff833fe3cff80fcf3ffc80ff20ffcbc3fd00ff4c3fd00fcbfff2
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 7742704637
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3de6b6b927000880039ac3de60000e300022db438c0466b6b92700002db418000080000e323338000180000000006000438000180bcce0000600119800038c
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f34e56dcb8010e35b73423348d6dcb8bcd235b72e2334e56dcb8bcce01aeed2333b72bbb40022b6e66b267badb99ac8cce01aeed2f33b72bbb4
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2644491909548) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x466b6e5694f79adb95a50466000d674f79800359d0008b6e567400000032010000da0c804119e56d3e4046635b4f90f798d6d3e43de795b4f90002000359d
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2333e56d75fbccf95b5d7c000656da478cce35b5d7ef338d6d75f0022dcadb3a67bb72b6ce0000dcae248008806b6ce99ee01adb380000d6da47
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 440466) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18225749200) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b72b6d32b68d6d6e5601ac0018000), (unpackWindows 8 3 5 0x99ee7bcc1198011bccf199c0020000), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2644491909548) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 440466) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18225749200) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 14142704637
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff3f3fc3c3f3f0fc0cff0f03cfc0f3f030000c03030000f030fc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3fe03ffc3fff00fc833fe003f4f0fdfc3f4f3fe
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 16702704637
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff80fff003f4f0fd00fc8f03c0c3f3f030000c03030000f000c1
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 20542704637
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 21822704637
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e95b629097aa56d8a4001e000e29097a80038a48dea000e290002000038c03e20000e31f138000180000000006000438000180ac4e0000602f58800038c
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f58b52bbb4000834aef300f88d2bbb4bd6234aeed00f8b52bbb4012eb6a6ab1f1bada9aac012e01a6ab1f1b8069aacac6e01a6ab2b1bada9aac
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438104275108) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e01a571897a80695c6bd6295b537400000697920000b6a5e4af58800349d000895b5374002000349d0000000c804000257320103e2000d2740f8a56d4dd
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f1bb52b6d7ac6ed4adb5df1b8d2b6d7ac6e34adb5c04bb52b6d7000034ae6fc000352b9bf001eb6a571897aada95c68deab6a571804b8d2b6d7
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438065460678) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592624588) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95b5a958d2b5b5201a40018000), (unpackWindows 10 3 5 0x2b1bbe37012f1bd497adeb103e2003c0020000), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438104275108) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438065460678) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592624588) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 23102704637
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9b80039ac01f201aeed3379800048c0022000e6b0f9b80039acbcd20000600002000048c0000000060004480001808cd20000600119800048c
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed7b7350f9bb5edcbcbe6ed7b72f00038d6dcd4cdf2f6beed0f9b8d6dcbc01f2b6beed337cadafbb401f2f6beed2f9b8d6dcbc
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113969076) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb6bdb98008806b6ce3e6e01adb3af9b806b6ce0000b6d4e080003db53820008000d69411980035a5cde6000d694000006b892
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2d7b5f7c07c8d6d7dfcdf235b5f7c07cb5ed7dfbe6ef6bdb9800035eda9fbe6eb6bdb98003bdaf6e63e6ef6bdb980000d6dac7
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072581768934) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf6bd6d7b5ed1ada01ac0018000), (unpackWindows 10 3 5 0x337c80f9be6e7cdf37982330022001c0020000), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113969076) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072581768934) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 158864637
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00fc8303c003f0f030000c03030000f000c1
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 222864637
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0c3f23ff40f20338c3d03f403c00c0c300304cfd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 414864637
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030fc83ce0ff40fd33f4ffd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 478864637
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3f20f383fd03040fd33f4ffd
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 798864637
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c0fc0030433c1000f3303c000c030303c0c0c0fc
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0f330fccf3f3300f38c3ce0c3f730fd00fcbc3ce
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1054864637
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0003c0c0f03f3c033c0f3f0000c030303c0c0fff0
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03f200f380fce0c3f43cfd0030403c1003f43ffd
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1118864637
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330fc83ce0ff40fd33f4ffd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091
