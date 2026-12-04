import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c960M : Machine 4 := unpackMachine4 21803173597
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001968ca0531dd737aac5c772cdeab005dd737aac5c775cdeab0002d737aa401772cdeab0000572d180000000006000001b2d180000b2cdea9131dcb37aac
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa6cb5238002d72d48e8ed77ae6f140548000302000a000123a3b58259bc501537ae6f140548259bc500000365a540005eb96952ed60966f14bb5deb9bc5
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99283585) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ed6096637a3b582598de01775cdd75931dd7375d65c775cdd75805dcb375d64c772cdd758002e6f5dbe015203662d8054deb98b65c76000252971dcb375d6
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a639bd73bf6b8e6f5cef2a62004b3bf6b88012cef000b9bd73bf6b8e6f5de600019bd5e5f6b88012de68ed77ae6378a988006de62a639bd77980028006ca7
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804734605534) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313588906266) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17ae412c80d9ae6f2cdf37a8012ae5a6cb40030000), (unpackWindows 10 3 5 0x171da63b0177b5c4a98c76b2ed602a40028000), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99283585) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804734605534) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313588906266) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 22187189217
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3eff08c3e0c0ff02f3080fd00c00f1f0083c2
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 22827189217
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc230fbcc2f00bf020f080fd33f40f100c00f00fc7cfd
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0cccc3ff0fc3fe3ff8cfe3cfbf3ef3fbffe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 22187197217
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3eff08c3e0f0fc02fc080f100c033003f7cc2
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 22827197217
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf00bcfd0ff4ffd0fc40fd00c03f003c4cfd
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ff0fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 23083045217
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3ff00803003c4c3e
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 24427045337
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3c330f8f3e30ffc02fc080cc00c033003c7cc2
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 24427045537
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc0230fbc3e0ff00f100c03f003f03f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 24491093217
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3c330f8f3e30ffc02fc080f100c03300337cc2
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 24491173217
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc0230fbc3e0fc40fd00c03f003c43fd
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 24747045217
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3c330f8f3e30fff02f3080f100c0330f00bfc2
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 24811045217
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f30bc0200c033103c7f02
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33f3cfc3c330f8f3e030cc3f
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 25067045337
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f330f8f3e30ffc02fc08ccc00c030c03c7cc2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 25067045497
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcfc0230f8ffc00c0cfc03c4c3f
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 25067045537
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f83f1f008c3e0ff0ffc00c03f033f00f1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffe0fcc0ff
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 25387045217
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbc3e33fbcfe0fc7c0200c03f003c4c3e
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 25451045217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef0f8cfef3fbc0200c00f10fc4c3e
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1067373297
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc70f000c3c3003c300c
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f8cfef3fbc32ffc4ccdf334c3e
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1195373397
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333fbc3e03fbcfef0c8ccdf33700c00c3c3003c4c3e
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 491373597
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc343f13fc7ff1c3c303c00c3c3003c00f1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ccfef3f8cc3f0c8c3efc34ccdf337c3e
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1131373597
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34ccd03c43f1f3370fc0ff303c00c3c3003f33fc
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcfcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 1195373597
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cc3fe33fbcfe3ff8c3ef337c3203c4030f0c303c3337c3e
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 6187397217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c3c3003c00f1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33fbcfe00ccc3e3337ccdf0cbc3e
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 12715397217
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cf00ff3f80fe33f8c3330fbccdf0c80f100c3c303337c3e
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 20523397217
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34ccd03c43f1f3343f03fc0cf000c3c30f3c3ff0
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ffcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 25451397217
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33fbc323f37fcd30f8ccdf3340f100c3c300fc43cd
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc3f33fcccf33ffbffef3cfff3
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 25515397217
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccf3f3ccffef3f83fefffbc3ef0c8c3e3334030f0c00f1f334cfe
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 107413297
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c003030fc323337ccd30f80f13c33f0c0c30030f0c000ccc330f1
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 171413297
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c3030f0c330c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c330fbc3e030fccdf3c400d3337c32
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 235413297
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30cc3e030fc32f334c3200fb0f1fc300f1cc30030f0c030c3c30ccd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 427413297
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3340cf10c337f30c0cc30f30c003c7f00c3ccc3f33000cc000303c0c3f0300ccc0030c
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf330c0cc33330cc0c3f000c00c3f030c303e3c3c8fcf2ff3340ccd0f334fccd3c0c8333e
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 491413297
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43310c30f0c00c3c30f033f0c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc3ec00c0c3f0c8cf203c4ccdf337cf2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 747413297
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33f00c00c30300c3ccc3f330cc030333030cc3c33000cc00030cc0c3f030c0cc33330
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf1cf3c4fcf1f33c70cf1333c43cf1c03c7f30c003c7330cf0c30330c3cc300cf1
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf23c3cbf0f2ff3373ccd3f334f032f33370ccd33337f0cdf0334f0cd033343ccd
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3f00cff33e300cf333e0c0f8333e3ccf800f3
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 811413297
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc30f0cfc3300c00c3c30003030c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330f803303cfccdc3c4c0d3337c32
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 875413297
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3f0c8ccdf334c3e03c4f0cfc3030c00c3c30cc330f1
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 1131413297
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4f0c00c3c300c33f0c
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfcfe03cfc3ef337c3230f8cfe
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 1323413397
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33c330fc0300330000c3c030fc0c0c330
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c43cf13f3c7f0f1fcc3000f13c3c40cf1
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c996tll c996tlr
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff03c3c0f3f03ff00ffccf8f00f0303c333e0c0fbf03e3c3cbf0cd3c0cbf032fc3c8f33e
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 7723413397
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c0fc33fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e0303cf3323fcc8303e3ff34f0323c334fccd3cf34fc32
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 10283413397
noncomputable def c998tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf0fcfc3f330ffcc3f0f00f0c3fc30000c03030fc0c00330
noncomputable def c998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcc003c7f0ccff333f3ccfcc303f0cfc033fc0c0cc33ff0c
noncomputable def c998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c998tll c998tlr
noncomputable def c998trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff323c3c8f0323f0c8f3323cf34ffcd00334f0cd3f3340032
noncomputable def c998trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3cf00f0303cfc0f0f0f8333e3cfc8fff20c0f83f3e
noncomputable def c998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c998trl c998trr
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c998t⟩
theorem c998tll_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tll.values = true := by
  decide +kernel
theorem c998tlr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tlr.values = true := by
  decide +kernel
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c998tll c998tlr (by decide +kernel) c998tll_closed c998tlr_closed
theorem c998trl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trl.values = true := by
  decide +kernel
theorem c998trr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998trr.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c998trl c998trr (by decide +kernel) c998trl_closed c998trr_closed
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 14123413397
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4330cfcc3000f10ccc3f330000c3f03000cc3f00c
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc333e3c0fc0c3f3c3c8fcf203334fccd3c0c8303e
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 15403413397
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cd0ccc4f331fccc4f30cfcc33f00c000c3f0300cc33f031
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0fff03f030fc3c3ffc3c8303e3c0cbf0323c3c8f03f
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21803413397
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c0fc33fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e030fcf3323fcc8303e3ff34f0323c334fccd3cf34fc32
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 23083413397
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c0fc30300cfcfc3fff00f033ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc303e3fcc800f20f0f8f0323f0c8f3cd3c334fccd3ff34f332
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 107413497
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f3cfcf00f1c0f033c00c3030f0c333c
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f0f8c03330fc32f3c4ccdf334c3e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 171413497
noncomputable def c1004tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc333303f0c3fc3000cc3f0300f0c33030000c030303c0c33c30
noncomputable def c1004tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0cf3f03c3f0f3fc3c3f3c3fcf0fccc0f0f0fc3c0f03c
noncomputable def c1004tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c1004tlll c1004tllr
noncomputable def c1004tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031f30c73f3c3fcf3ff3c03cf3cf3ccccf0f33cfccf03f3c
noncomputable def c1004tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30d00334cc0df3034c30df33c4c00d003c7c0f1033c7c00d
noncomputable def c1004tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1004tlrl c1004tlrr
noncomputable def c1004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1004tll c1004tlr
noncomputable def c1004trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccd3f334cccdf33343ccd3c337f0cdf033430cdcc3340ccd
noncomputable def c1004trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332cc3cb3c323f0cb3332fcf3730320cf3733cd3cf34f032
noncomputable def c1004trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1004trll c1004trlr
noncomputable def c1004trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc03fcc0c333ecccfbf003cc0f83c3ecf3c8fcf20c0fb3c3e
noncomputable def c1004trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c3fcf0ffcc30cf0f33c30f30f3cc3cc30cf0c3fc30cfcc3
noncomputable def c1004trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1004trrl c1004trrr
noncomputable def c1004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1004trl c1004trr
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 6 3 2 0xfcfcc3f00), c1004t⟩
theorem c1004tlll_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlll.values = true := by
  decide +kernel
theorem c1004tllr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tllr.values = true := by
  decide +kernel
theorem c1004tll_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c1004tlll c1004tllr (by decide +kernel) c1004tlll_closed c1004tllr_closed
theorem c1004tlrl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlrl.values = true := by
  decide +kernel
theorem c1004tlrr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlrr.values = true := by
  decide +kernel
theorem c1004tlr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1004tlrl c1004tlrr (by decide +kernel) c1004tlrl_closed c1004tlrr_closed
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1004tll c1004tlr (by decide +kernel) c1004tll_closed c1004tlr_closed
theorem c1004trll_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trll.values = true := by
  decide +kernel
theorem c1004trlr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trlr.values = true := by
  decide +kernel
theorem c1004trl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1004trll c1004trlr (by decide +kernel) c1004trll_closed c1004trlr_closed
theorem c1004trrl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trrl.values = true := by
  decide +kernel
theorem c1004trrr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trrr.values = true := by
  decide +kernel
theorem c1004trr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1004trrl c1004trrr (by decide +kernel) c1004trrl_closed c1004trrr_closed
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1004trl c1004trr (by decide +kernel) c1004trl_closed c1004trr_closed
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 235413497
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc3e330fc32f334c32c0fb0f1fcf00f1ccf0030f0c033c3cf0ccd
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 427413497
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f337c3230fbf3c03c433c00c3c303cf0ccd
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 491413497
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc340c0d0cc343f3c030f0333c003c7f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc33f30cf3c30fc0c3c3e0cc0cf0c33fcc8fc323ccc8ffcd3f334f3cd3c0c8303e
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 555413497
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f13337ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33ef3c8c3ef0f8f3e
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 747413497
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330fbccdf0cbc3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 811413497
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 875413497
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc3ef337c32f0fbf3c03c433c00c3c303cf0ccd
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 1195413497
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4ccdf334f3c00c3c300cf3f3c
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cc3fef0f8cfef3f8ffe
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 2603413597
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003c7fff0ff3c3f3f00ccf3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f80ccf3ccc8ff320c0f8ffcd3c0c8fccd03c34f0cd3cf34fc32
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 7723413597
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7f33c003c7f03c000c3f03000cc0333c
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf0333c303e3c0c8f0f23f3c8333e
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 9003413597
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ff30fc3c3fc30000c3f030030c3f330
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc43f3c3fcf0333cfffc0f03c3f0f0f33c
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1015tll c1015tlr
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c30cf0333c303e0c3c83cf20f0f8f3323c0c8fc323cf34030d3c334fccd3ff34ff32
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 10283413597
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c7f0fcfccf3ff3cff3f03cf0fc0f00f30000c3f0300c3c0333c
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccf3cf3cf0cf0ccf83f3e0333cfcf23cfc8033200f34f0323c3c8303e
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 14123413597
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcf0320c0f800f1000c3f0300ccf0f0cd
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 16683413597
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8f0f23c337f0cd3c0c8f33cfccf3f03c000c3f0300ccf000f1
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fff0ff033fc3cff3ccfbf33e0c0fbf03e0ccf8f0ff
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 20523413597
noncomputable def c1019tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdb772be6ed36dd8135bb42af72be6ed36dd8072bb4000b9be6eb0abd8072bb42af604d6ed0002caf9bacdb6200012300028072bac00012bbc60000000001802ace00006036d3800018000019bbc600002d6f9bac
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x558e57dbe000b9bbd63b6dd80006a6000a000163805580003826eda0000e08002caef58e5eda000e4740005de32810156000e4776dde6f9bb4db775be6ed0abde6f9bb40000000ca05bb6800391d
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738154486708) c1019tll c1019tlr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17b6a6b7de65eda395f799bb68e57de62af79be5b78abdd6f96dedb775be5b7b6dde6f96de2af72be5b7b6dd80726dedb7604d5b79bb68009dd65eda000e329bb680038ca2af601c9b7b6ddcaf96de
noncomputable def c1019trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1bb6df37cef01577cdf3bd7b6df37cef5eda9adf3bdbb68e57cef01569adf3bdbb6a6b7cef0156395f3bd7b68009ac76eda0026b1c0000e577975edb7cdf799bb6df37de600017cdde5d7b68e57cef
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904455941606) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23051075006) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66f9adf32be6f9ba6b71cae04d403966ef95de00240018000), (unpackWindows 7 3 5 0x1b6ecabdb76d5eda02ac0028000), c1019t⟩
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tll.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlr.values = true := by
  decide +kernel
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738154486708) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trl.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trr.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904455941606) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23051075006) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 21803413597
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb63bdef753ad8813bdd4eb629def7500028072bac00000000600ab38000180eb620001233ad88009dd4
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17bbdd70d405e8135c35017a9dd70d400062ef281000bbae2fd0000000328100012bbca04055800391d
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711691252) c1020tll c1020tlr
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2f5bbdeeb1cbd6813bac72f5a9deeb1c00057177972f5bbdd63880000e577972f5a0026b1cbd681358e2017a9ae1b7805eeeb86de2f5a000e328002800058e000a395faf8002d717ebe017a01c9b78bd6a7758e2
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x37bda77b0277bae135c57171cafbdd53ba813500e400240018000), (unpackWindows 5 3 5 0xbd2f5a02ac0028000), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711691252) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 23083413597
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0cff00ffc0ff23c0c803f20c0f800f10cff03ffc0c3f00030fc0c0333c0f3f0f0cd
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 43421217
noncomputable def c1022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30340031030c400f1fcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1022tll c1022tlr
noncomputable def c1022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff34fccd0cf34f3cd0c334f0cd0cc340f0d0fc343ccd
noncomputable def c1022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f83f323fcc8303e3f0c833320c0c8f0320f0c8f332
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1022t⟩
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tll.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlr.values = true := by
  decide +kernel
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trl.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trr.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 107429297
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cf3efcf833ef3c8c3eccfbc323337ccd03c4030f0c3c0cc3c4cf2
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 171429297
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33403100c3c30f0300f1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cf3efcf833e33cbcf230fb33e
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 299429297
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0330f1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ff3e000f33ef3c8c3e0cf8f3e
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 427429297
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd003c430cd3c334f00c000c0f030fc0c3f00c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030ccf8f33efccf8303e0c3c8f0f2fc3c8033e
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 491429297
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cf3efcf8c3e33cbcf20cfbccd03c4ccd30c4030f0c3c0cf0c7c32
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 555429297
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033cfbf3e30f8cf2f3c833e30c8ccdf337c0c00c3c3003c7c32
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 811429297
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13334c3100c3c30f0300f1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf3efcf833e33cbcf230fb33e
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 875429297
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c3c30f0330f1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf3efcf833e33cbcf230fb33e
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 939429297
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c80f100c3c30f0330f1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccf3e30f833eccfbf3e
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 1131429297
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c30f030cf1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf3efcfbc3e33cbcf230f833e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1195429297
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfb0330cfbcf230f8f3ef0c8ccdf337c0c00c3c3003c4cf2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 7723429397
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c3c8303e0ccf800f13c334300c000c3f030fc030f032
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 107429497
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3c00c3030f0c00f1
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf3efcfbc3e33cbcf230f833e
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 171429497
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33703100c3c30f0f00f1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf3efcf833e33cbcf230fb33e
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 299429497
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c80f100c3c30f0f30f1
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00cf3e30f833eccfbf3e
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 427429497
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033cfbf3e30f8cf2f3c833ef3340f13334c3c00c3c30f0f3c32
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 491429497
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f034ccdf3340f100c3c30f0f0c0d
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cf8f3efcf8c3e33cbcf200fbc3e
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 555429497
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033cfbf3ef0fbcf230f833ef0c8ccdf337c3c00c3c3003c4cf2
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 747429497
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf230f8f3ef0c8ccdf337c3c00c3c3003c4cf2
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 811429497
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3e30f8cf2f3c833ef3340f13337c3c00c3c30f0c7c32
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 875429497
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf230f8f3ef0c8ccdf337c3c00c3c3003c4cf2
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 939429497
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf230f8f3ef0c8ccdf337c3c00c3c3003c4cf2
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 1131429497
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf230f8f3ef0c8ccdf337c3c00c3c3003c4cf2
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 1195429497
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbccdf0c80f100c3c30f0f0ccd
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 7723429597
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7f33c003c7f03c000c3f03000cc0333c
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf0333c303e3c0c8f0f23f3c8333e
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 20523429597
noncomputable def c1048tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeb7bbbeeed00028135be4eb7b5beeed0002eefbbac2afb5beeed0abeeefbbb4ee6200012300006eef1802e620001233ad3800018000000000600ab3800018000015bbc600002d6fbbac
noncomputable def c1048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa01cb2b8abe8072cb6000bbbbd638002800058e000b5bbd63bade80006a601560000e097d6800391d6f5a000e4740005de3281eb7a04d6f9000000032810156000e475bd68000382
noncomputable def c1048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738332990436) c1048tll c1048tlr
noncomputable def c1048trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeb7bbbedb797d6a6b7eeeeb7b5bedb7bade81356de2afb5bedb78abeeefb6de6f5a0027b59bdc80038ca5f5a0027b5805c80038ca01569adfaf8055df77ebe5f72000e328abe81356de
noncomputable def c1048trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17d6df77df76f5b7ddf7ddbd6a6b7df701569adf7dd7d6a6b7df701577ddf7dc05c8009ac75f720026b1c00026b77975f5b7ddfbb9bd6df77eee00017ddde5dbdc8009ac7
noncomputable def c1048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913045876462) c1048trl c1048trr
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4045457009846) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x377dd6fbbeee9adc09aeeefadde00240018000), (unpackWindows 10 3 5 0x3ade957d6f72bee405cb7ad5f5a02ac0028000), c1048t⟩
theorem c1048tll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tll.values = true := by
  decide +kernel
theorem c1048tlr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlr.values = true := by
  decide +kernel
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738332990436) c1048tll c1048tlr (by decide +kernel) c1048tll_closed c1048tlr_closed
theorem c1048trl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trl.values = true := by
  decide +kernel
theorem c1048trr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trr.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913045876462) c1048trl c1048trr (by decide +kernel) c1048trl_closed c1048trr_closed
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4045457009846) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 1323437217
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff1ffc70f000c3c3003c00f1
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0c8c3ef0fbcfe
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 2603437217
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f30f830fcc3cccdf3340f100c3c30c3c7c32
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 3883437237
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4cf1f3c4c0c00c3030f0c00f1
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc3ef0c80f2c3cbc3e
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 3883437257
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f1333703100c3c3030300f1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc3ef0c80f2c3c830f
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 3883437377
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c3030330f1
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc3ec3c803ec0f830f
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 3883437437
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f30f80f2c3c830ff3370f13334c3c00c3c3003c7c32
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 3883437457
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc3e03cb0f20c3fccdc3c4ccdf0c4030f0c0c3c03c7c32
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 3883437477
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f30f80f2c3c830ff3370f13334c3c00c3c3003c7c32
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 3883437577
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c3030f30f1
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0fec3c8c3e03f830f
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 3883437597
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c3030f30f1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c3ff0f033c30fc3c803e30fb30f
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 5291437217
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320034ccdf3340f100c3c3000c70f1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0c330f8003c00f0c3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 5355437217
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0c330f80c30c3fc32f334c32c3c4030f0c00f1333403e
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 5547437217
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd003c4f0cdfcfc3f0f0ff3c3fff00fcc03330fccc00c30000c3f030ff0c3ff30
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f33f0c330f3330c03033030cc3c30c0f8f3323fcc8f0323cf34ffcd3f0c83c3e
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 5675437217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd03f34f0cd0ffc000f103334f0f03f3c03330000c3f0300fcc033f0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c0f0f3330c03c303f0c030303c0c0f32030c833320c0f8c0c3
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 5931437217
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323034ccdf3340f100c3c3030c70f1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 5995437217
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c0f3c3cf30ff0c8ccdf3340f100c3c30c3c4c3e
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 6251437217
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32ffc4ccdf3343f100c3c3003c4ff1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c0f3f0f8cfef3fb0f3
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
