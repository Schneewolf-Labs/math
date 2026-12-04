import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c481M : Machine 4 := unpackMachine4 565397357
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33c833103c43f133303cc00c00f00330fcc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0fcfe3ffbffe3cfbf3e30fbc3e0cf8cfe
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 821397357
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0cc40f1f0f7ccc00c00cc3333c31
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc3efcf7c3233cbc3e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1205397357
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433103c43f133303cc00c03f00330fcc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccffefff8cf333fbcfe3fc8c3ef0f83fe
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 181437357
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e030fc3e33c8c3e3cf80f100f4ccc00c00cc0cc433d
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 245437357
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33c833103c43f133303cc00c00f00330fcc
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe030ccfef3f8ffe0cf8f3e00f8c3ef0fbf3e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 437437357
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e030fc3e33c8c3e3cf833103c40cc00c0330333033d
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 501437357
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80c330fbc3e3cf80f10cf4ccc00c00cc0cc4cf2
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 565437357
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e030fc3e33c8c3e3cf80f10cf4ccc00c00cc0cc4332
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 629437357
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c3fcfbc3e3cf800333c80f10cf4ccc00c00cc0cc4c3e
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 757437357
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3e30f833d33cbc3e03c4ccc0cc4f0c00c0c0c033003d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 885437357
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80f330fbc3e3cf80f10cf4ccc00c00cc0cc4cf2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1077437357
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433103c43f133303cc00c03f00330fcc
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfe3ffbffe3cfbf3e3fc8c3ef0f8cfe
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1141437357
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc433d0f30fcc00c00cc3330331
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1205437357
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10cf4cf20f30fcc00c00cc3330331
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1269437357
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f10cf4fcc00c00cc3330331
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cff3e30fbc3e3cfbcfe
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1333453357
noncomputable def c496tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x143bf5c6c3ab5db1787c5aac007304c0a5000742605a90007426000018bb2c440001fbb2c4456300000600000000006001e300000600000000710140a3c007304c
noncomputable def c496tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x56d98bb68c43ad9fbb68c40029db152b800283bf52b83ad98bb68c45aad8bb808c0a75fbb808c3ab43bf787c56b43bf787c0a758bb808c5aadfbb808c
noncomputable def c496tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5958691551356) c496tlll c496tllr
noncomputable def c496tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xac9fbb8b0000000030a015a918bb8b000ac98bb8b005a91fbb8b0056983bf52f03ad800784fc5699db152f00015db15ce43a99db152f03a983bf52f056d800784fc
noncomputable def c496tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x15dc064753ab43a13e915aac00326310014398283d00143a1365100018a922290001fa922290001d960a0100018ae14150001fae14150a3c0032631
noncomputable def c496tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 59247105) c496tlrl c496tlrr
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5968389433540) c496tll c496tlr
noncomputable def c496trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xa758bc4cb55aad8bc4cb556b439848ad3ab5dc048ad56b5dc048ad0a75fa946995aadfa946990a758a946993ab5dc53e9156b5dc53e915aad8a946993ab439848ad
noncomputable def c496trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x140071e2200158bb3a5a00140000e0e1e4c0000e0e564c0000e0e5aaddb45ad90a743c25ad95aadfbc4cb50015dc572c90a75db45ad95aac3c25ad9
noncomputable def c496trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 718865714357) c496trll c496trlr
noncomputable def c496trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x3ab5fbb56d256b5fbb56d2568c3bf76a63ab58bb56d256b58bb56d2568ddb176a600443bf76a60045db176a60a6c0077e865a7c0077e863a8ddb176a63a8c3bf76a6
noncomputable def c496trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa743bf6cef5aac3bf6cef5aac000181f0a75db16cef5aaddb16cef5a7dfbb63160ae5fbb631656b4007570a5a7d8bb63160ae58bb63160a3c000181f
noncomputable def c496trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4034048513802) c496trrl c496trrr
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5901072986) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5958254280337) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 7 0xefdfbb62eddb1001c000), (unpackWindows 7 2 7 0x15ad3ab56ab0a7428f0014000), c496t⟩
theorem c496tlll_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tlll.values = true := by
  decide +kernel
theorem c496tllr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tllr.values = true := by
  decide +kernel
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5958691551356) c496tlll c496tllr (by decide +kernel) c496tlll_closed c496tllr_closed
theorem c496tlrl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tlrl.values = true := by
  decide +kernel
theorem c496tlrr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tlrr.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 59247105) c496tlrl c496tlrr (by decide +kernel) c496tlrl_closed c496tlrr_closed
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5968389433540) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trll_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trll.values = true := by
  decide +kernel
theorem c496trlr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trlr.values = true := by
  decide +kernel
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 718865714357) c496trll c496trlr (by decide +kernel) c496trll_closed c496trlr_closed
theorem c496trrl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trrl.values = true := by
  decide +kernel
theorem c496trrr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trrr.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4034048513802) c496trrl c496trrr (by decide +kernel) c496trrl_closed c496trrr_closed
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5901072986) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5958254280337) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1333461357
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c330ccc00c30300333ccc
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef03ccf2f3c8c3ecc34f0d33c7cf10c37f0d
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1333469357
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c7f31ccc4f3103c4cccf3300cc00c3030c330331
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3c8c3ef0f80f2c3c8f0d0c3730dfc34cf2
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1333517357
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc3ccf0f0fc00f30000c3c03000cc3c0f0
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f13c3c4ffcc3c3300ccc3cf300331
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf8303efc0f830f23ffc4330d0fc343cf2
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c0c0f3cc3ffffefc3fbfcfefcff8f00f
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1333533357
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ccc0cc40f1f3c00cc00c303033c0ccc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf230fbc3e0ff4ffd0cf4f3dfcf7ffd
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1333541357
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc3ef0fbf3d0cf4f3d33c8cf10cc40f13330030c0c00ccf333cf1
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1333549357
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4ccc00c30300333ccc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3ef0f8cf20cf4f3dfcf7cf2
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1333573357
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f13ff300ccc3cf30033100333c3f0f3fc3c0f0000c3c030f33c0f0cc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0fffffbfcfefcff8f00ffc0f83cf20c0f83f3d3ffc4333d0c3cbf0fe
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 1333589357
noncomputable def c504tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a01295b8000aeccecd007a00095b8fb6800256e0000000971400000000600ade00001800000eccc6000006669714
noncomputable def c504tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8eccd763eda66695b82b789767533eda4d295b801e894a56e3eda25295b801e934a56e007a66695b8
noncomputable def c504tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4319127705016) c504tlll c504tllr
noncomputable def c504tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66632816fdb34a5df0003e66977c0000000ca05bf6a52977c000e04a5df1bf6812977c000e94a5df0003cd2977c
noncomputable def c504tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6fda04aff44adfa52ecb5000e04aff440004d2ec9d000134b8a040006676895000094bb274002812ecb5
noncomputable def c504tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1237633) c504tlrl c504tlrr
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23219705724) c504tll c504tlr
noncomputable def c504trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800048e015aecebfc40004ed138200009764e08003e66bfd16fda94aff44003cd2bfd16fdb34aff440568003ff1
noncomputable def c504trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb7e94a52bbedf81294ae01fe94a52bbedf80094ae000aeccd23800025d999601fe00252b807f81294ae
noncomputable def c504trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747190092942) c504trll c504trlr
noncomputable def c504trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15a97667f8002e6696ba2b7e9765ba807fbb334aefb7f34a52b807fe6694aefb7f99a52b800280096ba
noncomputable def c504trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6fdb34ba99dbf6a52ea67000f34ba99dbf6812ea67015aeccf89c003e676a47000e04ba99c003a52ea67
noncomputable def c504trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23219670567) c504trrl c504trrr
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34306430126) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 978501585) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x4bb399d9d99cd2e4a5c04bb334cd294a5204a40048000), (unpackWindows 6 3 5 0xadfb7ed015a001c0028000), c504t⟩
theorem c504tlll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlll.values = true := by
  decide +kernel
theorem c504tllr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tllr.values = true := by
  decide +kernel
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4319127705016) c504tlll c504tllr (by decide +kernel) c504tlll_closed c504tllr_closed
theorem c504tlrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrl.values = true := by
  decide +kernel
theorem c504tlrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrr.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1237633) c504tlrl c504tlrr (by decide +kernel) c504tlrl_closed c504tlrr_closed
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23219705724) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trll.values = true := by
  decide +kernel
theorem c504trlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trlr.values = true := by
  decide +kernel
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747190092942) c504trll c504trlr (by decide +kernel) c504trll_closed c504trlr_closed
theorem c504trrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrl.values = true := by
  decide +kernel
theorem c504trrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrr.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23219670567) c504trrl c504trrr (by decide +kernel) c504trrl_closed c504trrr_closed
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34306430126) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 978501585) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 2741445357
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc3ef00ccf2c3c4c32f3cbf31ccc4f31c0c403003330cc0cc40f1
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 2805445357
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c00ccc330331
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03f00fcf2c0c8c3233c8c3e
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 2869445357
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c00ccc330331
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00cc3e30c8cf2f3c8003
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 3125445357
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03cf0033c03c303e0c3cbf0f2cc0f800f13ccc7f331f00c4003000333c0cc00cc73032
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 3189445357
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc703100c00ccc330331
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fcf2c3c4c3233c8c3e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 3381445357
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc703100c00ccc333c31
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3ef0cccf2c3c4c32f0cbcf2
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 3445445357
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc703100c00ccc330331
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3ef0cccf2c3c4c32f0cbcf2
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 3509445357
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc3ef0cccf2c3c4c32f3cbf31ccc4f31c0c403003330cc0cc40f1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 4021445357
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c00ccc330331
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03f00fcf2c0c8c3233c8c3e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 4085445357
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30f8c0333cb0f1c0cbcf2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 4149445357
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003300cc3ec0c8cf2f3c8003
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 4469445357
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c00ccc333331
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03cc3ec0c8cf2f3c8c03
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 4661445357
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c00ccc330331
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cfcf2c0cbc3233c8c3e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4725445357
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cfcf2c0cbc3233c8c3e
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 4789445357
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc33f0cfcf2c0c8cf230f80f13cc7f310cc403003330ccccc70f1
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 4917445357
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30f8c3333cb0f1c0cbcf2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 5237445357
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0ff3cb0f133c8c3efcc73313cc70cc00c00cc0cc40f1
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 5301445357
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100c00ccc333031
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00fcf2c3c4c3233c8c3e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 5365445357
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003300fcf200cb03233c8c3e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 5941445357
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc4c3100c00ccc333c31
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cfcf2c3c7c3233c8c3e
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 6005445357
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cfcf230cbc3233c8c3e
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 6325445357
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c3ec0cc0f100c00cc0cc4cf2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 7733453357
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0034cf230f833100c0c0c03300f1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 7733493357
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0034cf230f833100c0c0c03300f1
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 7733533357
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef03c03d03f4cf2033033100c0c3030300f1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 7733573357
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf433103c43f13c300cc00c00f030303cc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe3fc8c3e3cf8ffe
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 7733581357
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f4cf230f833100c0c0c03300f1
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 9013453357
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c43f10cc43cc3f300f103303f0cfc00f000c3030c3c0ccc
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcffffbcfe3ffbc0ff0f8ff230f8f0d303430d33c8cfe
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 9013509357
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f13034f0d0f3033100c00f003300f1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe00f8c3e3cf8ffe
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 9013533357
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef03cc3d33f4cf2033033100c3c30f0300f1
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 9013573357
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf230f80f100c00cc0cc4c3d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 9013581357
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc4c3d3cf433100c00cc0f300f1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe3fc8c3e3cf8ffe
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 9013589357
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f130f4f3d0f3033100c03f003300f1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe30f8f3e03f8ffe
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 9013597357
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c00cc0cc4c3d
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 10293445357
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f33c8c3e0cc403003300f1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 11637445357
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f03c4cf200c00cc0cc4c3e
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 11701445357
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3100c703100c00ccc330331
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00f000f00333cbcf230f8c03
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 11765445357
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbf3103c70f10cc733100c00ccc330f31
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc03f3c8c3e000fc03
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 11957445357
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f03c4cf200c00cc0cc4c3e
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 12085445357
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e00c8cf23fc833103c40cc00c00f00f303f1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3cf03003c00333f8ffe300cc0f
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 12341445357
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0ccc3e00cc00ff0c833103c4c3100c00ccf0c4cf2
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 12405445357
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3330f8033003cc32f0c833100c00cc03c4cf2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 12597445357
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f133c8ff20f3033100c00f003300f1
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f33f8ffe00cfc0f
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 12661445357
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03c4cf200c00cc0cc4c3e
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 12725445357
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00f03c40f200c00cc0cc4cf2
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 14133477357
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f3103330cc00c0c30f0c0331
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e00ff03ff334cf203370cd3337cf2
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 14133493357
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc00cc4330cfcfc3fff00fc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfcf03f0c0f83c3e3f0fcffcd0c3c8fccd03034f0cd3cf343cf2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 14133509357
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c400cc033300331ff3c3f3f0000c3f030fc3c3fff0
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc3f3e3c0fcf33f0f3c8303e3cf34ffcd0c3c8333e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 14133533357
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0ffcfdf0f4cfd33c833103c7c0c00c3c300330c3d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 14133549357
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4ccc00c3c300333ccc
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3ef0f8cf2fcf4cfdf3f7cf2
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 14133557357
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd33c8c3e0cc40f100c3c300330cfd
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 14133573357
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc7fccf3303cc3f30331
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ffdfff4cfd0cf4f3dfcf7cfd
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcffe30f8f3e33fbc3f
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 14133581357
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33cf000c3c30fcc3ff0
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40f10f33fcc0cc43f1
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c557tll c557tlr
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcffe3cf8cfef0fcff2fff4cf20ff40fd33f7cfd3ff4c3e
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 14133589357
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0cfc300ccf3c03f000c3c30fcc3ff0
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d03c43f13f33fcc0cc4c3d
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c3e3cf80fe03c8cf2f3f4ffdfff4ff2
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0ff8ffefffbc3f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 15541445357
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc703100c00ccc333c31
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3ef00ccf2c3c4c32f0cbcf2
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 15605445357
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c00ccc330331
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc03f00fcf2c0cbc3233c8c3e
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 15669445357
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c00ccc330331
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00cc3ef0c8cf2f3c8003
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 15989445357
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccf230fbc030cc40f100c00ccf0c7c32
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 16181445357
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230fbc330cc40f100c00ccf0c7c32
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 16245445357
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230fbc330cc40f100c00ccf0c7c32
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 16309445357
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230fbc330cc40f100c00ccf0c7c32
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 16821445357
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc703100c00ccc330331
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3ef00ccf2c3c4c32f0cbcf2
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 16885445357
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc03f00fcf2c0cbc3233c8c3e
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 16949445357
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c00ccc333331
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00cc3ef0c8cf2f3c8003
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 17269445357
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3ef00cc3f03c7c3200c00cc0cc4cf2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 17461445357
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230fbc330cc40f100c00ccf0c7c32
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 17525445357
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8c3ef0cc0f100c00cc0cc7c32
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 17589445357
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8c3ef0cc0f100c00cc0cc7c32
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 18101445357
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc3ef00ccf2c3c4c32f3cbf31ccc4f31c0c403003330cc0cc40f1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 18165445357
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc03f00fcf2c0c8cf230f80f13cc7f310cc403003330ccccc70f1
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 18741445357
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230fbc330cc40f100c00ccf0c7c32
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 18805445357
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8c3ef0cc0f100c00cc0cc7c32
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 20533453357
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f30fcc0cc40cc00c00f00fc0ccc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fcc3e0c34cf23fc8cfe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 20533461357
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0c34cf230f833100c00cc33300f1
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 20533469357
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f233c8c3e0cc40f100c00cc333030d
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 20533493357
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfccf230f8f3e0cc40f100c00cc333030d
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 20533533357
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fc33d0ff4cf2333033100c0cf003300f1
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 20533541357
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0fc33d33c8c3e0cc40f100c00cc3330cf1
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 20533549357
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cf4cf230f833100c00cc33300f1
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 20533573357
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433103c43f133303cc00c00f00330fcc
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccfe3fc8c3e3cf8ffe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 20533581357
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfccf230f8f3e0cc40f100c00cc333033d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 20533589357
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fcc3e3cfbc3f03c80f10cf4ccc00c00cc0cc4cf2
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 21813469357
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd03c43f133340cc0f303f000c0cf03fc0331
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffcff8ffef0ff0fe33f8c3e3fcb03e03f83fe
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21813509357
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f13334fcd0f3033100c00f003300f1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccfe30f833e3cf8ffe
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21813517357
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffcfcc3e3cfbc3f03c4ccd00c00cc0cc4cf2
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 21813533357
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fcc3d33f4cf2033033100c3c30f0300f1
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 21813549357
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0fccfd33c8c3e0cc40f100c00cc333033d
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 21813557357
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf230f80f100c00cc0cc4cfd
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 21813573357
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcc3e33c8ff2f0fc0f133f43cc00c00cc0cc4ffd
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 21813581357
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f433100c00cc0f300f1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe33c8ff230f8ffe
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 21813589357
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c43f133f43cc00c03f00330331
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe3fc8c3e33f8ffe
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 21813597357
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43f133f433100c00cc0f300f1
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcffe3fc8c3e33fbc3f
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 23093445357
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30f8cfef0fc0f133c83cc00c00cc0cc4ff2
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 24437445357
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff3fc80f133c83cc00c00cc0cc4c3e
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 24565445357
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f133c8ff20f3033100c03f003300f1
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3f33f83fe3ff8cff
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 24757445357
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cf23fc833100c033003300f1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 24821445357
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f8cf23fc833100c00cc03c43c3
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 24885445357
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833e0cc8cf23fc833103c40cc00c00f00f303f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcfc3f0fccc333f8ffe0f0ff3f
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 25205445357
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cf23fc833100c00cc0f300f1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 25397445357
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203c43f133c83cc00c03f00330331
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffe0fcccff
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 25461445357
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc4cf23fc833100c00cc0f300f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 25525445357
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3fc8cf20fc833100c00cc03c4c3e
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 3894037357
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf2c0f8c3e0cc40f100c0cf003303fd
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 2614269357
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc40f10fc40cc00c00f00fc03cc
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f83fe3ff8c3e33c8ff200f80fe
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 5302245357
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f8003003c0f130c803100c00cc0cc4cf2
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 5942245357
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8f3103c70f130c433100c00ccc333331
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cfc03c0cf30f8033003f0cf
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 15414269357
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f3433103c43f13fc00cc00c0cf00fc03cc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffccfe0ffb3fe30f80fe33c8ff2c0fb0fe
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 18102245357
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf2fcc40f1c3c4331ccc70cc00c00ccc0c4f31
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f30fbc03f0fccff
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 18742245357
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3f30fbc3333fc0f1f0cbc3100c00cc0cc4cf2
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 18806245357
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fc3fff0cfc3f33ffc3233c833100c00cc03c4c3e
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 51525377
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x30230f803003300f1
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 179853377
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c08c3e03c4030033000d
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 179861377
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c33c08302cc08c3e00340f1c3c70cc00c00cc00c4c02
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 179869377
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xb0f1003403100c00ccc3300f1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030cc3e0c0b3023c08003
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 179877377
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030cc3ecc08f02000cc02c3c400d00c403003330cc03c4302
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 179893377
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c08c3e03c4030033000d
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 179901377
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030cf020c0b30230f800d03c70f100c403003330ccc0c4c02
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 179909377
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c400d000803100c00ccc3300f1
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030cc3e0c0b3023c08003
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 179917377
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030cc3ecc08f02000cc02c3c400d00c403003330cc03c4302
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 179933377
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc03c4ccc3c300cc0f30cf03fc0f3000c0c3003c0c0c
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0ccfe0cf8f3e3ff830200f80fd00f433d0ff4c3e
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 179941377
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c70f100f403100c00ccc330c31
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030ff020c0b3023c08c3e
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 179949377
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c33c08302cc08c3e00f40f1c3c70cc00c00cc00c4c02
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 179957377
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c403100c00ccc333031
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030cc3e0c0b3023c0b003
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 179973377
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffe030cc3e0ff430233f803d03c43f1033003003c03f00f300fd
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 179981377
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c08c3e03c4030033003d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 179997377
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c08c3e03c4030033003d
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 243845377
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffe030ccfe30f80fe0ff830203c43f1033003003c03f00f3003e
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 2867845377
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30c0033c08c3ec00c302c3c4c0200c403003330cc03c7302
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 15667845377
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b0f1f008c3100c00ccc3300f1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c0033c0bf0230fb003
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 16947845377
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3000cf0230fb0030c0b0f1300b0cc00c00cc03c7302
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1779845377
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c00ccc333331
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80c3c30ccc2cc08f02fc0bcc2
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 3059845377
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c70cc00c00cc00c4331
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f00f30fb003030ff02330b302f0083023c0bcc2
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 4339845377
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4002fcc73313cc40f1f0c703130c70cc00c00cc00c4331
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c03f00330f8003030ff02330b302f0083023c0bcc2
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 15859845377
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3130c7c3100c00ccc330331
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c0fcc3ec00c0c3fc08cc20c0b3023c0bcc2
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 17139845377
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4c023cc7f3103c7c310cc70cc00c00cc30c7331
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c0fcc3ec00c0c3fc08cc20c0b3023c0bcc2
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 22259845377
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc23fc4cf10fc43020cc43cc3f300cc00c00f033300f1
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc0c30f0f33f3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 755845377
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cc3f30f0c00c00f030300cc
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03cc33e0c0803e30f8f3e
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 819853377
noncomputable def c642tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c30c33c30cff03f3c0c3f0300303cf0333c3ccf0033c00030300c0c0f0c33c33cf0
noncomputable def c642tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3033ccccf30c3cc00f3303ccf0f303ccc33333cccc03330c0cc0c33330ccc33333ccc
noncomputable def c642tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c642tlll c642tllr
noncomputable def c642tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc733f13cfc7c3f1c0fc4c3f10cfc73cf10c3c730f1003c43fcccff333031c03c403f1
noncomputable def c642tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd30f37c3cd00f343ccdcf33703cd0c3343f0dcfc34330d0c037300dccc3730cd
noncomputable def c642tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c642tlrl c642tlrr
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c642tll c642tlr
noncomputable def c642trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c08f30203c08330230c0bc302ccc0803020f00b3c02cc0083fcdcff3430023c00b0302
noncomputable def c642trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3ec3cf8cf3e3ccf8c33ef0cf80f3e00cf8303e3c0fb3f02f3c083f023fc0b033e
noncomputable def c642trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c642trll c642trlr
noncomputable def c642trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccfc03330cccfffeff3f8f3fe300cf3cfefc3f83cfecc3fb3f3e3fcf830fe3c3f8fcfe
noncomputable def c642trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3c3fcccff3f0fcf03f330fcc0ff3f33cf0cf3333cfc0f3c03ccc0f3033cc03f3
noncomputable def c642trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c642trrl c642trrr
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0xfcc3f0cc00), c642t⟩
theorem c642tlll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlll.values = true := by
  decide +kernel
theorem c642tllr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tllr.values = true := by
  decide +kernel
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c642tlll c642tllr (by decide +kernel) c642tlll_closed c642tllr_closed
theorem c642tlrl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlrl.values = true := by
  decide +kernel
theorem c642tlrr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlrr.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c642tlrl c642tlrr (by decide +kernel) c642tlrl_closed c642tlrr_closed
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trll.values = true := by
  decide +kernel
theorem c642trlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trlr.values = true := by
  decide +kernel
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c642trll c642trlr (by decide +kernel) c642trll_closed c642trlr_closed
theorem c642trrl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trrl.values = true := by
  decide +kernel
theorem c642trrr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trrr.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c642trrl c642trrr (by decide +kernel) c642trrl_closed c642trrr_closed
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 819861377
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c70f1303703100c00ccc330c31
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 819869377
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c4c0dc008c3100c00ccc3300f1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc08033
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 819877377
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc02c3c4c0d30c403003330cc03c4302
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 819893377
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c0080f1c3c4c0d03330cc00c000cc030c31
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0bf02f008302cc08c3e
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 819901377
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc037c3103c70f100c703100c00ccc330c31
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc3ec0cc0f3cc08f02300bc020c0bf02
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 819909377
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c343cc00c00f003300f1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03cc33e0c0803e30f8f3e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 819933377
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfd0c08c3e03300f100c3c30f030c3d
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 819941377
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c4c3100c00ccc333c31
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 819949377
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc02c3c4c3d30c403003330cc03c4302
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 819957377
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c70f130f4c3100c00ccc333c31
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ecc08f02fc0b033
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 819973377
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e03c40300330c3d
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 819981377
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03ccc3e3ff430233f8cfd30f40fd03c403003303cc0fc43fd
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 819989377
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43cc00c03f003300f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cccfe0c08c3e03f83fe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 883845377
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f303c40300330302
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 3507845377
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c3c4c020c0b03100c00ccc3300f1
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccc33fc08c3ec0cfc33
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 4787845377
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c080f100c00ccc3330f1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccc33fc08c3e00cfc33
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 8627845377
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f00ccc33f0cc0020c080cc00c000c03c4c3e
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 11187845377
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc430200f83cc00c00f003300f1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f33cf8cfe3ff83f3
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 16307845377
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c3c7c020c0bc3100c00ccc3300f1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc08c3ec0cfc33
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
