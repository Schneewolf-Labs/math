import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part045
noncomputable def c413M : Machine 4 := unpackMachine4 10303628647
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2dfa0003793bbe8000de42dfa0cd36d0b7ed1b0db4eefb46c36d3bbe8334db42dfb06c36d0002d1b0b9c000a0cd2e70002800040800000000403bb28000100000b06c2e73bbec1b0db4
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdf76d837b0405be68dec1016ed837b06fdd800b9bddf76002e6f6fddb60dec100000021e56fdd8002795df760009e540003607281df760000a04000000228100019a1ca04000000b9bd
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3289273860737) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2dfb06c1bbbbbec1b06ee000b06c1b780098000caeeee600032b8002d1b06deeede000162800041b038200000cd0e0afdd8019ed1df779a37b0405b8019ed1df760067b4400780005a2
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2fdde68d877df779a361df7ddb60d877016ed8361defddb60d877016f9a361dc0000019a4fbf76006693fbbe83346eeeefb46c1bb8b7e83346ee0000d83605f7dd8019a4f
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789956986606) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3289381396161) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6419a51b083619a35b068000), (unpackWindows 7 3 5 0x1ddf4b7eefbbbf7602dc0028000), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3289273860737) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789956986606) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3289381396161) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 18495628407
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef00cc3f00f40fd0000c0000c4c32
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 19135628407
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30c8c3e33f803d0000c0000c40fd
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 21823628687
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c3203f4cfd0ff40310fc4cfc0000c003ff003d
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffef0ffcfef0f8cfe3ff80ff
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 23103628427
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c00c7f3cc000c40ff1ccf33c0cc0cf33000c00000300030330f3cc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff0c0f800ff30fc803f2c0fcbc3f2c03f7003d003f7fff1cffc4fff1000f43032
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23103628447
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c803f203ff4c0fd30ff4cffd000f4003103fc433cc0000030000ff3000fd
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff303ff3ffe003fcc3ffccffb30fe0cff8303e03fc83ff2cc0f83ffe
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 23103628487
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803d03f43fd3f300310000c0033303f1
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff33f8ffe0fc8ff230fb03f
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 23103628647
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200fc8f3fd003f4f0fd3fff4003103fc433fc0000030000fff0003d
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff003fcf0ff3cffff3fe0fffbf0fe0c0fbf03e0cffbfffe
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 23103628687
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc403d03f4ffc0000c0033f0031
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f30f8cfe3ff80ff
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 159788447
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303033b03d30cb0cec3c703103c4c0c0000c0000c403d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 159788467
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc403d03c70f10fc4fcc00c4c0c0000c003333031
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cf38c030c0c0cec338cf2c0c8c32c0383ce
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 159788487
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f0ce30c80cec00c03d03c70f100c40003000c0cc0c703d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 159788687
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c40310000c0030f3031
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0330c80cec338303
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1567788407
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030c03d0000c0000c4c32
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 2847788407
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030c03d0000c0000c4c32
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14367788407
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030c03d0000c0000c4c32
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 799788447
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf0ce30c80ce0ccc03d33c7cf100c40003003c0cc0c703d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 799788527
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccccf100f4c323033c0c0000c000030031
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 799788727
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0f00fc00000c003303c3c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccccf23fc80ce00f433d0cc4cf13fc4c32
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 3487788407
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccc0cec0f4c32c0c4000300003100f70ce
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1119788467
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fc80ce0f38cf2ccc8f32c3cb3f2
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 550188487
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3203f80310000c00303003d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 3951788407
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32c0c8c3230f403dc0f7c3d30c4031c0c4c000003000f003c31
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cffefff8c0f0ff8cfef3f80fef3cb03ec3fb3fe
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 4015788407
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb03dc0cb0310000c0000c403d
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc03303c3fec0f80fec3fb3fe
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4591788407
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf230cbc3dc0cbc32c0f703100f7c000000c0000c4c3d
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffff8c33f03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 4655788407
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf2c0c8c3df0f4c3200f7031f0c7c000000c0000c703d
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fffe30cfc0fcffbcfe0ffb0fec0f80fe33f8ffe
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 20527788747
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0fe0ff4c3233f80310fc40fc0000c0033f003d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 22383788407
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3e03fbc0300f40fd0000c0000c4c32
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 23023788407
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd00f40fd0000c0000c4cfd
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff33fbcfe30fbc3e03fbc33
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 24495788407
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80fdc3f4c32c0c403d0000c0000c703d
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0cc3f03ff3c3c3fbc030f0cfc3
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 25135788407
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32f0f8ffdf0f4cfd30cbc3100f7c000000c0000c4c3d
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330ffffe33fbcfef0cfc3f
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1337388487
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c0fec3fb03dffc403d30cb3f1c0c43f1f3300003000ccc00c4ff1
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 2617388487
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c0fec3fb03dffc403d30cb3f1c0c43f1f3300003000ccc00c4ff1
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 3897388487
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04002800bd542eba001f571bae8007d5c015a7fbf530ad69fefd4c000000004000028000408000a7fbf531ad69fefd4c
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad6fdf36e9000bf7cdba4056fdf36e92b5bf7cdba4add00f7ee1000005d4a040000008895017403dfb85add00f7ee1
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 132067969) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1bae80ff7ead774001ff8800280ff7ea2eba03fdfa8000000bac6eeb00000e080001fef9960022000168805d0007fe2
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1add00ffc3f017400030bc05d00ffc3f2b7403ff0fdbac0007bfe2b747fbe7d9add1fef9f62eb0001effb5dd0000c1f
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24997984758) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 802085143426) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xff3fde002c0038000), (unpackWindows 11 3 5 0xdd74baeebba6b7456e805d35ad2b5a02b40028000), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 132067969) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24997984758) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 802085143426) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 7737388487
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f4c3203f80310000c0033303f1
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 9017388487
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03f8cfe30c8c3d0ff7c320fc403130c7c000000c00333003d
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 10297388487
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f4c3203f80310000c0033303f1
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 14137388487
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fb03dffc403d30cb3f1c0c43f1f3300003000ccc00c4ff1
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 15417388487
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100f73f130c43f13fc7ccc00c7c000000c003333031
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0ff0fef0c80fe33f8ffdfff43fd30f7c3dcff4c32
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 16697388487
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fb03dffc403d30cb3f1c0c43f1f3300003000ccc00c4ff1
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 20537388487
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f300310fc4fc00000c003300ccc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0fe30c8cf23fc83fe
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 23097388487
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff03f8cf23fc83fe00f40310fc4ccc0000c003f30c32
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1337388687
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c31f0c43f1f000cfc00030003000031
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0fe33fbcfefff4c32f0f43fd3ff7c32
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 2617388687
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0fec3fb03dffc403d30cb3f1c0c43f1f3f00003000cfc00c4ff1
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 3897388687
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe3c03cf0f2f00c83032003f803f1000f430fc000003000000c40ffd
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 9017388687
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef03fc320ff4c3203f83f100f4cfc0000c0000c4c3d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 10297388687
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef03c0fd30c8c3e00c43f10000c0033f003d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 14137388687
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0fc403d30f4cfc0000c00f000031
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3fbc323ff7ffd30c80fe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 15417388687
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c43f100f4cfc0000c00f000031
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03f8cfef3f8c320ff4ffdfff7c32
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 16697388687
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfef0cbffd30c80fe0ff43f100f4cfc0000c0000c4ffd
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 20537388687
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00f4c3203f80310000c0033f03f1
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 21817388687
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0fccfd30cbc3e00c43f10000c0033f003d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 23097388687
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fc3fd30c80fe00c43f10000c0033f003d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 127788447
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80310000c00033003d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 5311788407
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03f80030f0c0fd30c80310000c0000f4c3e
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 18111788407
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80fdc3f4c32c0c403d0000c0000c703d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0cc3f03ff3c3c3fbc030f0cfc3
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 2879788407
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe0f0c03d0000c0000c4c32
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 15679788407
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3200f4c3d0000c0000c7c3d
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0ff03f8cfef3f8cff
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 767788427
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0fe30c80fe0fcc03d00c70313330000300300cf33303d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 767788447
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3f8c3203f83f300f4031c0c4ccc0000c00f33303d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 5951788407
noncomputable def c473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4c3100f40310000c00f003031
noncomputable def c473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fbc3e03f8c32f0f4cfdf3f7c32
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c473tll c473tlr
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00fffcc00fcfcfcfe00cc3f33fcc0cf
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tll.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tlr.values = true := by
  decide +kernel
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 18751788407
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c3df0f4cfd00c7c310000c00f00003d
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f303f8cfef3fbc3f
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 3519788407
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcf0fe0fccff330c803dc0f40310000c00c0c40fe
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 16319788407
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c803d0000c0000c7c3d
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f303f8cfef3f8cff
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1151788427
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c00c7f3cc000c40ff1ccf33c0cc0cf33000c00000300030330f3cc
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f3f0fcc03f3003fb00fec0fcc003dc00f4fff10ffc73ff1fffc43032
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1667148467
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf430c00c4f000000c000c0000c
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0c30f0c0f230c83323cc83f2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 10307148447
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f1033c4c031ccc300031003c7300c00c3330000000030000c030330c
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf0330c00cf3033c03320ccc83032000f4c03dcc0cb3332
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 10307148627
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00f033c00c4cc00000c003c00fc0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033ccf230c83323cc8ff2
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 10307148667
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf33c83323cc8ff200f433c00c4f000000c0000f0c32
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 10371148407
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf4f000000c0000c4332
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 10438348407
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33100f43c03f000313c000c00000c000c00cc0
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c30e030c0cf33c8ff230c83323cc800e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 10470348407
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c403d0cf4cc00000c003c00fc0
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c03e3cc8cf23fc833e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 10947148447
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf1000f40031300c4c0f1cc030330c000003000cc003330c
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf0cccb33320c0cb303200cc80cf3
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 10947148487
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c80031000f4c03dcc030330c000003000cc003330c
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf303cc0cf30cccb3332300ccccf3
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 11014348407
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf4c3230f433100f433d3f00cc00f00f000000c000300031
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf0c380f3333fcf23fcbf320cc8f3233cbff2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 11023948407
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3ccf7f33d0ccf4303dcc0f7333d000f70031cc0c4f000000003000000c7003d
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c380f0ec0c38f00e00c38c30e3c3c8c332f0cc803320c0c8f032c0ccbf0f2
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33cc3cf3c33cf00f3033ccccf3f00ccff0effc383f0e33c3bcf0ecfc3800f3
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3c30cfcc33f33cf0033cc3f3f0fcc03f33f3cffcf3c0fcf00cf
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 11030348407
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f4f3d30c80310000c003c0003d
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333fff23ccbf32f3c830e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 11039948407
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf4f3100c4c3100f7f00f303c000000c003c03fc0
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc0f3033fcf2ffc8f32f0c8332fcc830e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 11046348407
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3230f433d3cf4fc000c4f000000c00330003d
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333cff2ffc8cf23ccbf32f3c833e
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 11055948407
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc8f0f20c0c8333d3c3f7f0323c0f7f031000f7f000000003000000c7f03d
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cf0cf3c00cf033cc33f33c33ff0333c3cff33e0ccf8f33e03cfbf0f3
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 11062348407
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3d30c8c3d0cc403d0cf4cc03f00f000000c000300031
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf0cf80f3333fcf23fcbf320cc8f3233cbff2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 11078348407
noncomputable def c494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3303f0003030c0f00330000030003000f00
noncomputable def c494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30c43313cc7fc00f033c03f00031
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c494tll c494tlr
noncomputable def c494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233cbc320cf4f3d30c8332
noncomputable def c494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cf0effc8c0e0c380f3
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tll.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tlr.values = true := by
  decide +kernel
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494trl.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494trr.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 11110348407
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320cf4f3d00f7fc000c4c3df303f003303c000000c003c00fc0
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf03cc33e3cf80cfffcbcf23fcbf320cc8f3233c8c3e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 11145548407
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833100f433d3300fc00000c003c00031
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f033c00e3cc8cf23fc80f3
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 11331148427
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf030cc0cf30303c0cc00300c00000300000c00330c0
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3310f3300031300c4cf0ccff00c00c30c3030cc
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200640) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccb303200cc8333230cf4cf3d00fc4003d300f43032
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033c0ccf30f3c0cf3cf3cb33f2cffc800cf
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200640) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 11331148447
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb3032300f4c33d33cf4003100fc430cc0000030000f330003d
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0033cc0cf0333f33f2cffcb30f20ccc83f32cf3c80cf3
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 11331148487
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3c0cf03cc3323ccb00f00f40310fc4f000000c003330c32
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 11651148447
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3c0c0cf0c0f03d30cb303c3c703103c4c0c0000c0000c403d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 11651148467
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c40310000c003033031
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ccc3033f303c0c8c320c0cf03
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 11651148487
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cf03033c30330cb003cc0c03d03c70f100c40003000c0cc0c703d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 11651148647
noncomputable def c503tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x375dc172aac05b705caab375d8172aacdd772642ab016dc990aac05b605caab375d8000aacdd770642ab0002800040800000000403752800010001b60002ab016dc190aac
noncomputable def c503tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdba8000281aeea0000a0775dc972c30dd7705cb0c016dc172c3005b725cb0c016dc990c30dd7605cb0c016dc190c3005b725caab375dc190c30dd7726430c016d8172c30
noncomputable def c503tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804746951340) c503tlll c503tllr
noncomputable def c503tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bba800bdc9b6ea002f72400b2e4cdc1aeeab933706dbaae4cdc1000c002f726bbab20cdc1b6eac833706dba800279536ea0009e56bba800279500000021e5400b320cdc1
noncomputable def c503tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2dbaae587ed002cb961fb4dbaae587edb6eac861fb400b32187edaeeab961fb400b2e4bdc936eac861fb6bbaae4bdc9b6eac82f72400b320bdc9b6eab92f726bbab2187ed
noncomputable def c503tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005053189577) c503tlrl c503tlrr
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c503tll c503tlr
noncomputable def c503trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17230300010642c6f757c9725e2dd5f05c9788167c1725e2059f25c9788167c9905e2dd5e05c9788167c1905e2001e000168b757c1905e2dd5f264178816781725e2
noncomputable def c503trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb2e4b93f01b7064195ebbaae4b93f002cc82e4fcdbaae4b93fb6eab92e4fcdbab20b93faeeac82e4febba800b93f0000002e4fcdba800b93fb6ea002e4fedbab20b93f
noncomputable def c503trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77138715) c503trll c503trlr
noncomputable def c503trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x375dc97265705b725c995c16dc17265701b705c995f75dc17265701b725c995c06d8172657dd7605c995f75dc99065705b7064195c06dc99065705b7264195c16d8172657
noncomputable def c503trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2dbaae4c86f002cb9321bcdbaae4c86f002cc8321bc0032e4c86faeeab9321bcdbab20c86faeeac8321bc0004972b5b00012642d6c0004172b5b000cc8321bedbab20c86f
noncomputable def c503trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68750171) c503trrl c503trrr
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804738684503) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3803059324298) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x125ca0b9017293210641726320c5c96c82c0058000), (unpackWindows 9 3 5 0x2dbdd76036c00b5b75aeea6dd40030000), c503t⟩
theorem c503tlll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlll.values = true := by
  decide +kernel
theorem c503tllr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tllr.values = true := by
  decide +kernel
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804746951340) c503tlll c503tllr (by decide +kernel) c503tlll_closed c503tllr_closed
theorem c503tlrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrl.values = true := by
  decide +kernel
theorem c503tlrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrr.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005053189577) c503tlrl c503tlrr (by decide +kernel) c503tlrl_closed c503tlrr_closed
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trll.values = true := by
  decide +kernel
theorem c503trlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trlr.values = true := by
  decide +kernel
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77138715) c503trll c503trlr (by decide +kernel) c503trll_closed c503trlr_closed
theorem c503trrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrl.values = true := by
  decide +kernel
theorem c503trrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrr.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68750171) c503trrl c503trrr (by decide +kernel) c503trrl_closed c503trrr_closed
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804738684503) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3803059324298) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 11651148687
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c40310000c0030f3031
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff03033f30330cbc030c0cf03
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 11721548407
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce0c0c3c300f4c320000c0000c40f2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 12291148447
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ff33033f33330c83333ccc03d33c7cf100c40003003c0cc0c703d
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 12291148467
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa895027fa6b794009fd34de5000000008a0409f9e9ae48000000004000028000508027e0002cd009fb5ade50
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3efc80003820013a6f23f4004d35c8fd4fec0000e08004e9b4fe900120037f44004d352fe90012d6d3fa4004b5bc8fd
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1372107836573) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35b4d270001a96920c000369a48300014d4b49c0989e9a6f20262d6b5bc8098e9ad6f202634d35bc800001b4483
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x127a6a5fc09f80077db4fde001e99c004e9ada47027e03d34fc000000da470012d6b691c004d34da47
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110841127) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281703082) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x7a6b4da35b401e94d4a9a6e9ad6b5a00340038000), (unpackWindows 4 3 5 0x27e9fbc0048000), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1372107836573) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110841127) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281703082) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 12291148487
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdd0e0000a0407dcacbc48db772b2f12007dd96bc4801f6b5af1236ddad6bc48db7765af12007d816bc4801f6002f1236dd800bc4801f600028b00000000100a1ca0000400002800040801f6b95b1036dd816bc48
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3edb65e1fb4fb6ad787ed000f65e1fb4fb681787ed3edb65cb76400381787ed000eb5e1fb4fb6ad72dd93eda05cb764003ad72dd9000f2b43767743800279500000021e54003800bdc9000e05cb764003d972dd9
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16858e0cfba0000383000005c8e0f6d7cacb5e2db5f65ad788077cacb5e201deb95978b6d7ad6b5e2db5e05ad788077ad6b5e2db5e002d78a877800058a001e0001688077800b5e201de05ad788077d96b5e2
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xeb95a1bc003cacb93f01f6b959b4c003d96b93f000eb5ae4fcfb6ad6b93f3edb65ae4fc003816b93f0000002e4ff743800b93f000165cac7c0004ad0b1f3ee805cac7c0002d72b1f01f6b5cacdcfb6816b93f
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48587651) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018005485) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb95acb92d7202e52b42565d96b5ad605ac0058000), (unpackWindows 6 3 5 0x7d9f743edbba1c0038000), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48587651) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018005485) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 12291148647
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7dc98bc483eea0000a0407d816bc4801f6b5af12007db16bc4801f60002ab007dae4cc40000000004037528000100000a000102007d800bc48
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xec5e1fb4003b172dd9000e05e1fb4003ad787ed000f26437640038172dd93eea0009e540000008795000e002f724003ad72dd9
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32163830000b958e0c077c98b5e201deb931788000017238301de05ad788077ad6b5e2dd5e000162800780005a201de002d788077b16b5e2
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb9321bc003b16b93f000f262e4fc07d81726573eea002e4fc003816b93f0000b5cac7c0003172b1f0000002e4fc003ad6b93f
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77138719) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016694765) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc5c96b901729320b9324c5b16b5ad605ac0058000), (unpackWindows 4 3 5 0x1f67dd40038000), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77138719) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016694765) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 12291148667
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3c3f0f0f33c3ff00fcc03cf00f03c3fc00fc003cc00f0000000030000f000f0c0
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c323c0cbf0320fcf43c3d0ccf43032000f430f10f3c433310c0c43c310fcc4303d
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33fffc80033fcfcbfcf23cfc8fff2fc3cbff323c3cbf332ff0c8f3323fcc8fcf2
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cffcf0cf3c3ccf3f33cf3cf0c33c3f0f0033c330f0303c030f03c3cf0cf
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 12291148687
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7dd98bc48dd4e0000a0407d816bc4801f6b5af12007db16bc4801f60002ab007dcaccc4000000000402a728000100000a000102007d800bc48
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b1787ed000f6661fb4003b172dd9000e05e1fb4003ad787ed000f66437640038172dd9dd4e0009e540000008795000e002f724003ad72dd9
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32163830000b958e0c077cacc5e23eea0000e0c000017238301deb5ad788077b16b5e2001e0001688077800b5e201de05ad788077d98b5e2
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7dae56657000f2b321bc003ad6b93f000ec5ae4fc003d98b93f0000002e4ff753800b93f3eea05cac7c0002d72b1f0000c5cac7c003816b93f
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93915935) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2918296061322) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5cacc5c96b90172b3212b32cc5b16b5ad605ac0058000), (unpackWindows 5 3 5 0xfb3eebba9c0038000), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93915935) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2918296061322) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 12611148427
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc403130c4c0ccf03fc03c330c03c03f00f000000c000c00cc03cc0
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccf0ccfff200cc30ffccbc323cc8f3d00f4c3d30cbcf2
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 12611148627
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d30f403130f0f3c03c7f00f303c000000c003c03fc0
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ccc30f033fcf2ffc8f3230cbc32fcc8033
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part045
