import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c413M : Machine 4 := unpackMachine4 25089889487
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f3fcfc033f0f0fcfc3f03cfc0c0f0f0c0fc303300000000300000300333c
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd0cff7f33d0ccf4f33d0c3f4003df00f7f00103ff0000100c07f03d
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccfc30ff0ccfc0ff3fc0fcf33f3f3ccf0333c3cc00f2000cbc032033c803f3
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffff3ff0fffffcff00ffc3cfffc3fc0cff3f3fc33ff
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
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
end SchneewolfMath.BusyBeaver.BB4.Part011
