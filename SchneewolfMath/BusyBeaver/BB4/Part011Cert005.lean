import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c414M : Machine 4 := unpackMachine4 2113889487
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe2ea01676d0000005991022ea01676d37c5800010000000000402ad3800010001160000402bbb0000408
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d5a000b274000000220100002cc8805fc58002ae401179945f51fc5e6517d40116000ab9175d8059970
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579206153288) c414tll c414tlr
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d76000ad9c8b78b32b47e2de2ccad1c8ba800068b5bf8016568800200595cae2ea0001a2c002000058ae2ea2cca3b57568000382e2de2ca3966bbe0002cad5d7600239648b78b28e5922ea2cca3b6bbe00005a2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536882349) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cc80010000), (unpackWindows 12 3 5 0xaef8b7f175df17522ebc5bc8b7aead7f16022c0020000), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579206153288) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536882349) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 3393889487
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc070001f0007f0fccc3f0f0fc00007303cf0300303c0030000000c003f000c030030fc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03cf0333c03f00f2fc0c800f2f03c800323c0f7f03d000f7c3013cc07f301c00f70032
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 4673889487
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x88040000af02010112000a771b44df4f6cc4cf2015f541b4480029dca266015f2b000000578102266015f2b00448000100000000004026b38000100cd120000400044df4f6cc
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa25a2bea8fd33c8002a5fa266000162d2da00574ea2266000162c8968afaa3f9e6800012293358000382000800012288998afa7e50008000ae9679a0002ba5a2662be9f9400200574c2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320031366045) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x15f4015c0010000), (unpackWindows 12 3 5 0x4cf33cd12da5133226744b4896a66b6d1202240020000), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320031366045) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 5953889487
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x301fc3f00001cc3f3c0fc0c3f0f0fc003f000c00c0f0f000000003000fc000c0fc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00fcc03cf00f3c0ccc033f00cc300ffc0c80032cc0c8f03d0c0f7303dfc0f400f2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 8513889487
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0007c3c03f0cfc030003c0000c00f000c3c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc33f0ccc0f00cbc3200f4c3df0f40f2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 9793889487
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03cbc33303c03200f4c3df0f7c32
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 12353889487
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100f4cfcf3f00010300c3c0000c00f0000fc
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc33003cc0ff0c80f2f0f403230c8033
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14913889487
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 17473889487
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 18753889487
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 21313889487
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 22593889487
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0c3c03f00c00000c00f0003c0
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f40010ff0ffcfff0301
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c425tll c425tlr
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff0ccc3f33fc0f200cbc323ff4cfdf3f43fdfff43f2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 897889487
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03d00c80f230f00010000c000300301
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 3585889487
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0007c0010c3f330fc00007c0c00c0f000c0000003000c0303303c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0ccf00f003cb00f2f03cb003d000c8f301c0c07c301000f70032
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 4865889487
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb30201a25a01679a00000002201bd12000a792f44800b6cc0112000a7908968059e68a5e99e3ee90002678fba425e99e3ee90044800010000000000401ba3800010000000166040044800b6cc
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e2cf28fef4b8b3ca3f225a00034bc899800058ba266000162e8968000d2f25e801653c8002000048a0008016530af448b3c7b50008000b2940448b3c7b54b740000e0a97a00594f2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1296274828445) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167801640010000), (unpackWindows 11 3 5 0x96eaf4b8097a5e84bd2896912dbd1202240020000), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1296274828445) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 17665889487
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 3649889487
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf033c00ff00303c0c3000cc0000003000003003cc0
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d300f4033d30cf4030100ff00ffc00004003d
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf233ff43ffd000c8c3fd303f430fd333f433fd
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0c33c3ccf0cf3cf3f33c0ccf0f33f3ccfff3
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1157089487
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30100c07030100004303ccc0f30001c00f0c0c0000f000c0000003000c0300c03c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0330c0cf30330c33b00ce3033b30ce303c800f2c03cb003dccc04003d000c800ce
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1160289487
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d000f4c03d00004333c0fcf003010ff000cc00cf0000c00000030000c300303c
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33f3ccf3f33c0cc33ce0ff38f0f3033c80032003c8c3fd303f4ccfd33ff430ce
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1163489487
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130f30c03300f000000c000300f3c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff33333b30ec338fcec03b0f20038332ccf403203c830e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1173089487
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3d0300403010fcf0033c03cf000010ff000cc00cf000f0000000300000300303c
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33cfcc3ff30f3ccf0330c3cc33f303f3830ce00f3800f2000c80f32033c83fce
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1176289487
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d00cf43f3c00004030103300303c00000300000300333c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccf0333c3ccfcf30c33833ce000c800f2033c83fce
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1179489487
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c80c3d000c803010fcf00001000f43c3c00300303c0cc0000000c0003c000fc00333c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33f3ccf3f33fcccfc333ccccf0f30ff383cce0cf380f0e033c8030e0c338f033
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1189089487
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0f200f403233fbc3c00040c00000c0030f0301
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 3777889487
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d000f4c03d00004333c0fcf003010ff000cc00cf0000c00000030000c300303c
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0c33c33cf3cfccf0f33f3ccfff3033c80032003c8c3fd303f4ccfd33ff4f033
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 22977889487
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100f43fc3ff00010f00c3c0000c000300cfc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff03c83f20ff4ffd00cbc33
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 2574689567
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003c03d00c80f230f00010000c000300301
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 3854689567
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003c03d00c80f230f00010000c000300301
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2606689567
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030130c04c00100007000100c04c0c00c0f000c0000003000c0303303c
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fcc03f00fe303c800fe303fb0032003cb003dccc04003d000cb00f2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 3886689567
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c070013cf00010c070c03300f000000c000300c3c
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0fe03cb0f2c3fb0320ccb33dc0f433d00cb332
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 15406689567
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x11b3c00002025b3c80000991d000000002100400046508dd6c0004d942335d00000099404010007d941784f046cf002650200006d941784f0010b000002000000000000800f207000002000000000994040010b00009564
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x46c00023d5c001f6505cf870000105e17df8000042335b4e0000105e17db8001b6508cf370001000956cb8000400000b0a0000108dd4c4806cf0994178d0046c26508cf407cf0994175d6cf2000001c08000400264b42
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179908397) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x6508c00996505c2650000080000), (unpackWindows 7 3 6 0x1f0046c001b11b3db3c8000100000), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179908397) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 3845089587
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe033c03d00c80f230f00010000c000300301
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 3880289587
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc1cc04f013004001c00430130f30c03300f000000c000300f3c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfccf80cfc0fb0f200f833ecccb0320ccb33dc0f433d00c80f2
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 5249889587
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00c80f2000c0010c040c00000c0030f003d
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 5313889587
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00c80f2000c0010c040c00000c0030f003d
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 5889889587
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc03300303c0ccf000c0000003000cc00030c0
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4003d300f4300100ff00ffc000040301
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2000c8c032003c833fd0ccf430fd0f3f43ffd
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c0ff3003cc0cf300fcc000f
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 15617889587
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fc03200f4c3d03c80fc00040c00000c0030f0301
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 16257889587
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d3ff00010c040fc33f00c00000c0030f03fc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fc03203c8ffd33f7cfdfff43f2
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 16645089587
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330130043010004c3c3cf3001c300f000300c000003000cc00cc0
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30380f2c3c8f0e0cc8032c0c833d00f703dccf7332
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 16648289587
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c040c10c04001c00730130f30c03300f000000c000300f3c
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff0c3800e3038f0e03c80320cc833d00f703dccf70f2
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 16651489587
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c070013cf00010c070c03300f000000c000300c3c
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc0e03cb0f23c3b0320ccb33dc0f433d00cb332
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 16683489587
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f40032000f4000100c04f03d3c3f0303c0c3f3f00000000300000303f0fc
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03fffc3f800ff0cffff03e0c3f8303efc0c800f23c0f8f0fe
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 18049889587
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30301f0c07c00100007000100c07c0c00c0f000c0000003000c0303303c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ff303f3c00c303f003fc00f2c03c80032000f7003dc00cbc0f2
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 18689889587
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f3fcfc033f0f0fcfc3f03cfc0c0f0f0c0fc303300000000300000300333c
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff43ffd0c3f4f33dfccf43cfdfc0f4003df00f7f00103ff0000100c04333d
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f03fcffcf300fcc303ffc3cff0333c3cc0cf2f00c800f23c0ccfcf3
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcfcffff3fc33ff033fcf0fffc3fc00ff3ccfff33f0c3fc3cff
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 18753889587
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f40032000f4000100c04f03d3c3f0303c0c3f3f00000000300000303f0fc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf0fffc3fc33ff003fcf03ffc0fff033003c8f0330c0fc30ff
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 21803489587
noncomputable def c459tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xea7a900053bc4033a900053bc40019dcdf79ba4000009df7953000000cdf7953000000000535100019d00053ba4675270000010000000000001000008700000100ea627000001000019d9df79ba4
noncomputable def c459tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x22010000000a6a20100087000027cc0008714efb7e400087de6fb7e4ea7a9cdf79bc4033a9cdf79bc4ea7a99df79bc4033a99df79bc44c7a99df79bc44c7a9cdf79bc4
noncomputable def c459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1345428570586052) c459tlll c459tllr
noncomputable def c459tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x33a914efbcf50000c14efbcf58f5310000299d0000014efb63100000de6fb631033a90000299d4f5310000299d00000009f561100000bedf5611000040000299d675310000299d
noncomputable def c459tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4f5310000038a675310000038a8f531de6fbcf5000040000038a033a90000038a0000cde6fbcf54f531de6fbcf56753114efbcf58f53114efbcf5033a9de6fbcf567531de6fbcf5
noncomputable def c459tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1395491060301045) c459tlrl c459tlrr
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3203572225) c459tll c459tlr
noncomputable def c459trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xc9df6fed60000ccdf6fed6033a9000028ce4c7a9000028ce0000c0004fed60019d14efb4be0019dde6fb4be00004cdf793aa00004000533aa000049df793aa0019d000024beea7a9000028ce
noncomputable def c459trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x33a914efb8e64c7a914efb8e60019dcdf794deea63dcdf794deea7a914efb8e60019d9df794deea63d9df794de0019d000534deea63d000534de6753d9df794de6753dcdf794de
noncomputable def c459trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1817754714059998) c459trll c459trlr
noncomputable def c459trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4f531bef37eee67531bef37eee8f53100a77eee033a9bef37eee0000cbef37eee0000c00a77eee4f53100a77eee033a9de6fb8e64c7a9de6fb8e6033a900a77eee6753100a77eee
noncomputable def c459trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xc00a77df70000cbef37df76753dbef37da70019dbef37da7ea63dbef37da76753d00a77da70019d00a77da7000040004fa9f000049df6fa9f00004cdf6fa9fea63d00a77da7
noncomputable def c459trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2521393819516654) c459trrl c459trrr
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4124997697124582) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2521390615888778) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xde6fb14efbcdf799df79bef3700a7700053cdf6f9df6f0004f0000200000), (unpackWindows 12 4 5 0xea63d0019d6753d8f531675314f5310000c4c7a9033a9ea7a90000400000), c459t⟩
theorem c459tlll_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlll.values = true := by
  decide +kernel
theorem c459tllr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tllr.values = true := by
  decide +kernel
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1345428570586052) c459tlll c459tllr (by decide +kernel) c459tlll_closed c459tllr_closed
theorem c459tlrl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlrl.values = true := by
  decide +kernel
theorem c459tlrr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlrr.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1395491060301045) c459tlrl c459tlrr (by decide +kernel) c459tlrl_closed c459tlrr_closed
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3203572225) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trll_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trll.values = true := by
  decide +kernel
theorem c459trlr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trlr.values = true := by
  decide +kernel
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1817754714059998) c459trll c459trlr (by decide +kernel) c459trll_closed c459trlr_closed
theorem c459trrl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trrl.values = true := by
  decide +kernel
theorem c459trrr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trrr.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2521393819516654) c459trrl c459trrr (by decide +kernel) c459trrl_closed c459trrr_closed
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4124997697124582) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 3) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2521390615888778) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 21806689587
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4ffc00043010f00c3c0000c000300cfc
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff0fc80fe0ff403203c83fe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 782697207
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00e00c803dc0f7032c304c0103040010000c00c004cc1
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 2126697207
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 3406697207
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 4686697207
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 5966697207
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 8526697207
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 9806697207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 11086697207
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 12366697207
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14926697207
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 16206697207
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100f43c1c304cc1cf070013007c000000c0000040c1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03fc0380cec33b03230cb0fd30f40fd00c800e
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 17486697207
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 18766697207
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8ffdfff7cfd03f4cfd0ff4c3d0f0403d00040003003c000307c3d
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f30cfc330f3bc3200380ce00ccc3f
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 22606697207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 25166697207
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4c3d3f043c1cf0403dc3070010307c000000c000004cc1
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f300ff033c33803303cf00e3038c32c3f403200380ce
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1038697227
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c004c010c070c03030c0000030000300001
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cc0f2c3c800ec0f4032c304cc100f7032
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1038697247
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c07301c300c0c0000c000300001
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f2003b00ec0f4032c304cc100f40f2
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1038697267
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c07301c300c0c0000c000300001
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f2003b00e00cb032330403dc0f40f2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1038697327
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc032030403d03c8c0c00040c00000c000030301
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1038697347
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803300f403203c80010c040c00000c0030300c1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1038697367
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803300f403203c80010c040c00000c0030300c1
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1038697447
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04c3c00040c00000c00c303001
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03803303cb0f2003b03d00cbcc1c304cc100f7032
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1038697527
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc03f0cfc0ff03c00000c000300c3c
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f200380320c040c100f40f2
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1166697227
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010304c0c00030003000001
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c800ec03b03200f703d00c80f2
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1166697247
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00ec0380f2c0f4032c3c8cc103070c100040003000c0cc00403d
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1166697267
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040010000c003033001
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380f2c0f4032c0cb0f2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1166697447
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c3040010000c0030f3001
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c800ec03b03200f703d00c80f2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1166697527
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c0000c000f000fc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f200380320c040c100f40f2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 798697207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c004c010000c000007c01
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc00ec0f4032c0cb00e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 862697287
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f400fd000f4f3c1fcf04303d00307f00c00004f0000000030003c03003c1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccfc033f0338003300ccff0f20003b3032000c830320c3c800ce
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1054697287
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0030c00f30033c00cc003f000000030000f00000c0
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3d003040cc1000f400010f030330c0fc300301
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0e000380c0e00c3800f203cf40032030c80cf2
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303ccccf330fccc333300cc0c33330cccf33
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1182697227
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c33300300ccc033300000000c0000c000c0c0
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0030430c1cc3043301000043001cc0073301
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce333c8000e30038c0f2000c8c032003c80cf2
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc303303338ccce000cf3033
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1182697247
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00f7c0c1000f700c1f000400c1303070001fc0300001cc03000000c000300c3c030c001
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c033c00ccc033c003bf0f2000380033cc3cbc0f20c3cb00f2c00c800f2303c8f0f2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1182697267
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc032300f40032cc30400c10c304003dccc33300c0cc3330000000030000c0300001
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333300ccc33330c0ccccce000cf303330338c00e00338ccf2303c80cf2000380cce
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1182697427
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c130f0f3c0007f003303c000000c003c03cc0
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333003830e03380320cc8f3d30f433d03f40f2
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 40297207
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e00c803dc0f7032c304c0103040010000c00c004cc1
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 43497207
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f40c10f07c000000c00000403d
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefffbcfe03f8cfe0ff803e30f8c32fff4032f0cbc3e
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 110697207
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0f803200f703dc0cb0c130040c10004000c000c00c004cc1
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 174697207
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300c03200f703d00f80c1c3040010000c00c004cc1
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 238697207
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c03c0cb03d00c803e33040c1c3040010000c00c00403d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 430697447
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001300703c0000c0000f0001
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8032330403dc0f7032
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 430697527
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f00fc33f03c00000c00030003c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303c83f200f803d00043010304032
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 430697587
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 15982697207
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3070010000c000004c01
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc03ec0f4032c0cb03e
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 17262697207
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8ffdfff7cfd03f4cfd0ff4c3d0f0403d00040003003c000307c3d
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f00fcc3f33fcc030ffbffe03fbc3200fbc3ef3fbc03
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 2030697207
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f04cc103070c10f04001c004c000003000f000c01
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0f80fec3f8032c0c80fdc0f4c3dc3f403e
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 3310697207
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c100070010000c00f0000c1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f03e03fb0fec3f4032c0f4c3d03f403e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 4590697207
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403d33043c1cf070010307c000000c0000070c1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f03e03fb0fe00cb03230f40fdc3f403e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 5870697207
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403d33043c1cf070010307c000000c0000070c1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0fec3fb03300c803e30f40fdc3f703e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 9710697207
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f00f80fd00c80fe00f40c10f07c000000c000004c3d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 10990697207
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f00f80fd00c80fe00f40c10f07c000000c000004c3d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 12270697207
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00c803e00ccc3d0f0403d00040003003c0003040fd
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 14830697207
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3f00f80fd00c80fe00f40c10f07c000000c000004c3d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 16110697207
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c3040010000c00f003001
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f4c3df0f7fc10f073c13f0403d
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3efff4032c0cb3fd33f7cfd0ff4ffd
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ff3fe03fb0fe0ff8c33
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 17390697207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f7c3d03f7cfd00f40c10f07c000000c000004c3d
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffc3330fccfffffbcfe0ffbc3ef0c803e03f8c33
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 18670697207
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f40c10f07c000000c00000403d
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3fe30cc03efff403203fbc33
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 22510697207
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3f00f80fd00c80fe00f40c10f07c000000c000004c3d
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 23790697207
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3f00f80fd00c80fe00f40c10f07c000000c000004c3d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 814697207
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f803200f703dc0c8cc103070c1c0040003000001f007cc1
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
