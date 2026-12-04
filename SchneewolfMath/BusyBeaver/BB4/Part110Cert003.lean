import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part110
noncomputable def c416M : Machine 4 := unpackMachine4 1032705437
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e30ccccd00c800e03f000100c3c3030f00c1
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 1032769437
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320038cfdfff00010307cfd
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1032777437
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0ce0f3803233f43fd003803d03043c103f0030f0c0c3c00040fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1032777457
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3303f403200383c100f400100c00fc0304c3d
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1032649537
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc000403c00c00f00fc00fc
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803200340cd0f3400e
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1032657537
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383cd00c80ce00340c10f040fc00c03f000040cd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1032665537
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383cd00c80ce00340c10f040fc00c03f000040cd
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1032689537
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3830330003800cd000c8030e0330400010030403f0000c00330003f00fc1
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1032705537
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03043c100343fc00c03f003f0001
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc0ce00c833200383ce
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1032713537
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x945000964d041404b317400032ef8110000000c80400062ef201000899be8a400033177c00008965df400006317790000000006000450133790228800266700450000201
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23318bab00098c62eac04a012cbab00098c5d4f9443800048300209662eac04a013353e0020965d4f88a200003820114cc631740456318c5d00080001438002331753e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18561469533) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x318c33184b318c5d98ba597026604b00048000), (unpackWindows 6 3 5 0x4a0010011445100020000), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18561469533) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1032729537
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x133f03fc3ff0c3c00c0c300fc00fc
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300380ce0f383fd0f0403d03f4032
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1032737537
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40fcc3f0ff000c03f0cfc3ff0
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4fc1ff043c1f0040c1c3073c1
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c427tll c427tlr
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3cecf380cec0c800ec33bffdcff4ffdf3f7c3d03f4cfd0ff4032
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1032745537
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff30fc33f0ff000c03f0cfc00fc
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070c1000700103043c1
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c428tll c428tlr
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfce30cc3cec338ccecf38c0e30c800ecff40fdc3f43fd00c80ce
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1032769537
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303383ce00c80fd0ff400e0f0400103043f000c00f003f003d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1032777537
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce00f40c10f040fc00c03f000040fd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1032793537
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3303cc0ce00c800e0f380fd0f0403d00040300fc00fc03043fd
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1032649557
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000400d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1032657557
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000400d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1032665557
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000400d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1032673557
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3300c800e03380c10f040fc00c00f0000400d
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1032689557
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000400d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1032697557
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000400d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1032705557
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000400d
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1032713557
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3300c800e03380c10f040fc00c00f0000400d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1032729557
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc03200f40fd00380010304c3c00c0c3003f03c1
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1032737557
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c00fcc3f0c01
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0cec33b0323f0403d00c800e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1032745557
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f70c10f073c133f000100c00fcc3f00c1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf0ce3338c3330c800e0ff73fd00c80ce
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1032753557
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000403d
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1032769557
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cc03d00c800e00040c100c00f003f03c1
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1032777557
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00fc000403d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1032793557
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3303cc0ce00c800e0f380fd0f0403d00040300fc00fc03043fd
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 2312641577
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc100c80c1c304cc103f30fc00c3030c0f0001
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e30cfc0f3fcbff2f3c83f2cfc800e
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 4872641577
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c00e3fcbff2c0383f2c304032000403003f30fc03073f2
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 11272641577
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00e0c38c33030403200c00fc00043f2
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 17672641577
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c1c30400100c00fcc3f3001
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fc00ecfc8ff2ffcbc0e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1032649597
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00040c10f040fc00c03f000f03fc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3303cc0ce0f3403200383ce
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1032657597
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38c3300383cd00c80ce00340c10f040fc00c03f000040cd
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1032665597
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38c3300383cd00c80ce00340c10f040fc00c03f000040cd
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1032689597
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10003400c10330403c103fc000fc000c0033003cc00001
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303300fcc00ce00f380fce00038030e00f340fcd000c80f0e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1032705597
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03043c100343fc00c03f003f0001
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330cccf30fcc0ce00c833200383ce
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1032713597
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe50133c45011499e3174000000320100018bb48040004e35711000899c6aa00004f176b8000000006000006317690228800266700450000201
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24f18bab00098c62ead4438000483011404ce24c0072678bab00093c5d4d8002631753601158c631748a20000382000800014380072671556
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18604985437) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x63189e3099e318bcf17026699c40048000), (unpackWindows 5 3 5 0xe011445100020000), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18604985437) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1032769597
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3ce30cc00e0ff4032033803d03043c103f003003c03f000040fd
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1032777597
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38c3300383fd00c80ce00f40c10f040fc00c03f000040fd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1032793597
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3303cc0ce00c800e0f380fd0f0403d00040300fc00fc03043fd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1096649537
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c33033403200380c10f0403c00c00f0000400d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1096649597
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f300c800e03383c1003400100c003c03040cd
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 21576673217
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0ce00c800e00cc3c1003400100c00f003040cd
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1096689217
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc003200038030e003040cc1000c003300000400cd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 2376697217
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c30430100c30300007301
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e30cf0f2c33403203c800e
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 1096713217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc000e00c3830330330400cd000c00001003040032
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 1096729537
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x133f03fc3ff0c3c00c0c300fc00fc
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300380ce0f383fd0f0403d03f4032
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1096769217
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce00f40c10f043f000c00f000040fd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1096777217
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0f0403d00c000103040fd
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1096793217
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30f3800e0338c330ff403d03f40c100c00010f04032
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 15240713217
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd03f34000d0000400c10c334f3f00ffc030f0000c0f0300cfc0fff0
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f03ccc303f00cfc00ce000cc0cf2000c800f2000383033
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1160729537
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x133f03fc3ff0c3c00c0c300fc00fc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300380ce0f383fd0f0403d03f4032
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1160769217
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00f0000403d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 3784769217
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c03200380ce03043c100c00f0000403d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 8904641217
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c000e00c383033003040cc1000c00330000040032
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 10184649217
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0f20038c33030400d00c00010c04032
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 21704657217
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc0ff033803200383ce03343c1003400100c03f003043cd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 21704665217
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc0ff033803200383ce03343c1003400100c03f003043cd
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 21704673217
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d03343cd00040c100c00f00fc03c1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fcc3303383ce00cc0f3
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 21704689217
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00ff00c3800320003803ce03f0400c10330403f0000c003300000400cd
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 21704705217
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200340cd0f340c100c03f000043c1
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcc3300380ce0f38cf3
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 21704713217
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc80ccd00f340fcd003040fc1000c003f00000400cd
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033cc03f303fcc033300f380fce0c0cc0f33
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 21704737217
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0040013004ff000c03f0cfc3ff0
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f4fc1c3043c1cf07fc1
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c482tll c482tlr
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fc3ce033b0cecf3b032fff4032cff4cfdf3f43fd3ff400e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 21704745217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f043fc1c03040fc1c3f0400013000703f0000c003f030fc000c1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03ff03ce30f38303300038300ec03f40032c00c803ce
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 21704769217
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f38c3300383fd00c80ce00f40c10f043f000c00f000040fd
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 21704777217
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc0ff033803200383ce03f43c100f400100c03f003043fd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 21704793217
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0f30fcc3ce00380ce30cc3fd00f40fd03040300fc00010f04032
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 22984649217
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0338c330f0400d00c00010304032
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 8969217
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce003403200380c100c00f000043c1
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 72993217
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 136993217
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 200993217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 264993217
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 392993217
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 456993217
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 520993217
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 584993217
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1992993217
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 3272993217
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4552993217
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 5832993217
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 8392993217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 9672993217
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 10952993217
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 12232993217
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 14792993217
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 16072993217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100343c103070c1cf04cf000040f000c0c30c3c0c01
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc033033b0cec0cc032c0c83cd03370cdcf3400e
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 18632993217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103c30f000c0c30f0c0001
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0ce00ccc3300c800e03370cd33340ce
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 21192993217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 22472993217
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23752993217
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343c100340cd0fc000100c0c3003c00c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03c83f200383ce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 11016993217
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30010f3c33cf00000730f0000c000f00c3c00cf0
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc34030d0cc34300d0030403c100037300d
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330003800ce03338033230f340032300c8c332
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333f00cf0333cccf3003ccc0f3033cc00cf
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 17416993217
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04c0103070c133c000100c00f0c3c3001
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fcc0e033b0ce00cb03200343cdcf3400e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 23816993217
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f340c10f0400d0fc000100c00f033c0c01
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0ff00380cec0c80f20fc83ce
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 840993237
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce00ccc3200340320038001030400c00c00f003303c1
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 840993257
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803300c8c3200380c10f040cc00c00f0000400d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 840993277
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803300c8c3200380c10f040cc00c00f0000400d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 840993337
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300c3800ce0c0c8000d000c8000e0330400010030400f0000c003300033003c1
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 840993377
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd1f93ca801207e4f2a28d81f93ca801347e4f2a20aa0007e24000000006000450007790a36c001de434aa0007e24
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x241403f29340027279841551bc9e6105ba50000a1da36c000080400000032012694000287400200efd29
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18522046977) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4d000753e55120000e08002000050e551a0002c788a20000382551a03bf5640027279869551bc9e61a5b620000382
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82a8001dbce8d81f93566d2a8000120dba500fc9d2241403f2749b0500fc9d2269403f27480481f93566
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2808103335230) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1856769083981) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f87e4c0038000), (unpackWindows 15 3 5 0x146e804d51b6d2a905528d80090551add289a5360a241402280020000), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18522046977) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2808103335230) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1856769083981) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 840993397
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0000400c100f0403cc000c000f0003300fcc
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300338003300ccc3ff20c0c830f20cfc8000e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 840993457
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103f30fc00c00f0c3c0001
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033033b0ce00ccc320034c0d00c800e
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 840993477
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c103f30fc00c00f0c3c0001
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330380cec338c323f0400d00c800e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 840993557
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803300c8c3200380c10f040fc00c00f0000400d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 840993597
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc100373c1c3043c13f070fc00070f000c00f003f00c1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff300cc3f3cfcf0ce333800e00c8c32033bcce
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 904993217
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300380ce00cc3c1003400100c00f00304032
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1032993217
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03200380ce03043c100c00f0000400d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1096993217
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03200380ce03043c100c00f0000400d
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 2440993217
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03ce000cc000e000c800f200338000d00f040fc1000040030003c003f00030400cd
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 15240993217
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0400c100f0403f0000c03030003c00001
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ce000cc000e003340032003c800ce
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 19080993217
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f07ff000040c10fc33f000c00f0c3c0ff0
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3cd3f37fcdc0340cd3f07fc100343cd
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc3cecf38033c338ccec3c800e033bcce
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1224993217
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc00330003800ce003cc03c1000340001000c000f0003040032
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 265033217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03200380ce03043c100c00f0000400d
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 777033217
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd00037000d3cf0403c10cf07f3c1cc00400010c00430f0000c000f0cc3c000c1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff33cfcccff3303cccc033f00cc3f33f033800ce30338c032f0f340032000380033
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 841033477
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c103f30fc00c00f0c3c0001
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0cec33803330c800e3f0400d00c8c0e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 905033217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300380ce00cc3c1003400100c00f00304032
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 73049297
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c3070f000c0c3003c0c0c
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300380cec33b0fd3f0403d03f4032
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 137049297
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c3070f000c0c3003c0c0c
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300380cec33b0fd3f0403d03f4032
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 201049297
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c3070f000c0c3003c0c0c
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300380cec33b0fd3f0403d03f4032
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 265049297
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c0001
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003033b0ce000c03200f40fdc3f400e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 393049297
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec00c03200f40fd003800103040f000c0c3030303c1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 713049297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c3070f000c0c3003c0c0c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300380cec33b0fd3f0403d03f4032
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 905049297
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c0c00c0c3003c0001
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf0cec0ccc3300c800e00f40fdc3f40ce
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 1097049297
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c0c0c00c0c3003c0001
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf00e033b0cec3f40323f0403d03f400e
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 73049497
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c133070f030f0c3000c303003c0001
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00c00ec0380ce03f70fd3f07fc100f4032
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 137049497
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c1c3c0c3c00c0c3003c0001
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e033b0ce03f70fd3f07fc100f4032
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 265049497
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c3c00c0c3003c0001
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0ce000f00300c800e00f40fdc3f40ce
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 393049497
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcef00c03200f40fd003800103040f000c0c3030f03c1
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 457049497
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0f000103040f000c0c30f0c0c3c
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c800e0338cfd30f7c3d03f7cfd
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 521049497
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c1c3c0c3c00c0c3003c0001
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0e033b0cec3f40323f0403d03f400e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 713049497
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c3c00040f000c0c30f0c0c3c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc00e033bcfd00f40fd33f4032
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 905049497
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcef0cc03200f40fd003800103040f000c0c3030f03c1
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 1097049497
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc00e033bcfd03f4cfd00c83c100040c130f003030c00f0f0f003d
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1161049497
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c3c00c0c3003c0001
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0cec338ccec3f403200f703d03f400e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1289065297
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800f00c8c3200380c10f040cc00c00f0000403d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 14089065297
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04001c0040c1c3c00cc00c0c3003c30cc
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce00fc00e30380cec3f40323f0403d03f4c32
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 73065397
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33830300c8c3200380c10f040cc00c00f0000403d
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 137065397
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33830300c8c3200380c10f040cc00c00f0000403d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 201065397
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13fc00ccc3303f000c00f0c3c33f0
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f73c103070c10f04fc1
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fcb3f200380f2cff403230cb0f2
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3cec338cce0f38fce
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 393065397
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf30001c33300c03303cccfc30f00fc0c3000c303003c000c
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d03f703d3f0403d0cf4cc10f040c10c07301c3073c1
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303830e00383f23fcb00e03c83323cc80320ff73fd30c8cf2
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc03000f0030c0c3cecf3b0ce3c380ce3338fce
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 457065397
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c3303cccf303f0cfc30f000c00f033c00cc
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fd00f703d0cf43c1cf040c10c07301c304fc1
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff23cc80f233c8c320cc80320ff73fdc0cb332
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cf38fce0c0f0ce3338f0e303830e03383ce
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 521065397
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c3303cccf303f0cfc30f000c00f033c00cc
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f433dccf73c13f070c1cc040c10f0403d
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e33c83f23fc83323ccb032cff403230c80f2
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce3f38303c338cce0c38f0e03383ce
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 585065397
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28a980003822514000267400200eda2922880000e0804500002010000000060004500076902514001e1300000003201
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x87859d4c00042ce713012803c2cac00039c84030128001d4d800021084030000e42100c00059ce403
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1e1601e10b3ace739c8721084200038000), (unpackWindows 5 3 5 0x94251402280020000), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 713065397
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d3f07fc10f040c1c3073c1c333cf003330f000c00f033c0001
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f33b0ce3338333003803230c8ffd0ff73fdfff40ce
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 777065397
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f3070cc00070f000c00f003300c1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33c338333cccc00ec038032ff0403d30c80ce
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 841065397
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0000400c100f0403cc000c000f0003300fcc
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc00ce00ccc3ff20c0c830f20cfc8000e
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 1033065397
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c3303cccf303f0cfc30f000c00f033c00cc
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f403dc0f433d0f073c1cc040c1c304fc1
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200380f233c83f230c83320ff73fd00c8f32
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338cce0c38f0e03383ce
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1097065397
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0043010f333cc00073f003330f000c00f00fc30cc
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f433dccf73c13f04cc103070c10f0403d
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e0fc8ff20038f3203c8c32cff40320cc8cf2
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 1161065397
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c3303cccf333f03fc30f000c00f00fc00cc
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f403dc0f433d0f073c1cc040c1c304fc1
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc800ec3c8cf20fc83323cc80320ff73fd30c80f2
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338cce0c38f0e03383ce
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1225065397
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf4003200f04003d00cf40fcc0000400cc000c000f000f3000c1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff300ccc0f33033cc000e0033833f20c3c83cf20ffc80cce
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1289065497
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330400103070c1c3c00fc00c303003c30fc
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f00e033b0ce00c8c32cf04fc100f400e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 14089065497
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c3040fcc3f00f000c3c30c3c0001
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce30fc00ef0380cef3f4032ff0403d33f4c32
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 73065597
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c300c8c3200380c10f040fc00c00f0000403d
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 137065597
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f070fc00070f000c00f003f3001
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0cec3383c330c800e03f70fd00c8c0e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 201065597
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c300c8c3200380c10f040fc00c00f0000403d
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 393065597
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f033cccf30fc0fc00f0c3c333000c03303cc33f0
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf40fdc0f4fc100f433d0f070c13307301c00430103073c1
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303830e00383f23fcb00e03c83323cc80320ff73fd30c8cf2
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c3cecf3b0ce3c380ce3338fce
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 457065597
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc00040fcc3f03fc0fc33f000c00f0c3c0ff0
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf73c13f0403d03070c10c073013c043c1
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f2c3c8cf2cff403203f70fd0ff4c32
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f3ce3f383c3c338cce0038c0e03383ce
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 521065597
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c3f03fccff03f0cfc30f000c00f033c00fc
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f433dccf73c13f070c1cc040c10f0403d
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0e33c83f23fcb3323cc8c32cff40320cc80f2
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f3ce3f383c3c338ccecc38f0e03383ce
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 585065597
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28a980003822514000267400200eda2922880000e0804500002010000000060004500076902514001e3300000003201
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x878d9d4c00046ce713012803c6cac00039c84030128001d4d800021084030000e42100c00059ce403
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1e3601e31b3ace739c8721084200038000), (unpackWindows 5 3 5 0x94251402280020000), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 777065597
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c103070c1cf070fc00070f000c00f003f3001
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3c3383f3cfcc00ef03803233f7cfd30c80ce
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 841065597
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf070fc00070f000c00f003f00c1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3383f3cfcc0cec338c32c0f40320038cce
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 1033065597
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc00fcc3f03f000c00f0c3c33f0
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070c1000700103043c1
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038c32003b3fd03f70fd0ff4032
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 1097065597
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd00f703dcf070c10f04fc1c0070fc00070f000c00f003f00c1
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cf38cce0f38fce033800e30380320ff73fd30cb0ce
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 1161065597
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc00fcc3f03f000c00f0c3c33f0
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcf04fc100f70c1000700103043c1
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0fcb3f23fc8032c3f43fdcff4c32
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f383f3cfcc3ce033b0ce333b3ce
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 1225065597
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc000e000c830320033800c100f0400fc000c000f000004003d
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 73073217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c0001
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0cec33800e3f0403d00cb00e
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 137073217
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0cec3380323f0403d00383c103070c1000403003c30f0c0073c1
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 16841073217
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c103070c1cf07cf000070f000c00f033c3001
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0cef0380ce300c032c0c8ffd0ff73fdfff400e
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 265073217
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0400100c00f0c3c00c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c0ce00f4032003b0ce
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 393073237
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000303c1
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 393073257
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000303c1
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 393073277
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000303c1
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 393073297
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300c800e03380c10f0400c00c00f0000403d
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 393073337
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000303c1
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 393073357
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000303c1
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 393073377
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000303c1
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 393073397
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300c800e03380c10f0400c00c00f0000403d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 393073477
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc000700100f303c00c00f0c3c00fc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc0e033b0ce00c8c32cf04fc100f400e
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 393073497
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000f03c1
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 393073537
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000f03c1
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 393073557
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce300c03d00c800e00040c100c00f000f03c1
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 393073597
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc300338300300038003d000c8030e0330400010030400f0000c00330000f003c1
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 457073217
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03200380ce03043c100c00f0000403d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 521073217
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03200380ce03043c100c00f0000403d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 1865073217
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c03200380ce03043c100c00f0000403d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 8265073217
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c03200380ce03043c100c00f0000403d
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 14665073217
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f40f000c0c30f0c0001
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0cef3f40320038c03
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 21065073217
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc03200380ce03043c100c00f0000403d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1993073217
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f3070f00007c3000c303003c00c1
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f03f00e033b0cef3f4032ff0403d33f400e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 3273073217
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c000100c3c3003c3001
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0cec338c33f3f4032ff0403d33f400e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 4553073217
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdff0403dcf070c10f04fc10004cf0f3c00f000c3c30c3c00c1
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30cc0cec33bc0f0038032c0c8ffd0ff73fdfff700e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 5833073217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf070f00007c3000c0c3003c00c1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc33b03330cc0320038cfd03f70fdf3f40ce
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 9673073217
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43c100f400100c3c3003c00c1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cc00e33f7cfd00c80ce
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 10953073217
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c000100c3c3003c3001
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033b0ce30cc00e00f4cfd00c8c0e
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 12233073217
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f40f000c0c30f0c0001
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03300c800e0338c33
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 14793073217
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3f003bcfd00c80ce00f40c10f040f000c3c300004cfd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 16073073217
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd03043c100f7cf000040f000c3c3033c3c01
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc33f0ff032003bffd0ff4ffd00c80ce
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part110
