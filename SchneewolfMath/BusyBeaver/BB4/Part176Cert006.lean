import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c414M : Machine 4 := unpackMachine4 20519397537
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf34f0cd0cf3400f100ff0f03103fc4f03c0ffc0fff03cfc000303c3c033f003fc030fc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3fff00fc33fe0fffbf0020ff34ffcd0c0f8c0ff
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23079397537
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cd3c334fccd003c403fc3c0c40ff10c3f0333c0fcf00ff0000c003f03c0f00cfc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff33ffc3fff3cffc03ff0cffc0ff0cff8ffc20c0f8fcc2fc008f0c23cf083ffe
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1319437537
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f03f000c3030c3c33f0
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7ffcf3f03fc3ff3c31
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c416tll c416tlr
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3fffef3f8ffe303fc3ef008c3ef334ff1ffc7c0dff34cfe
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 7719437537
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc00f0c3c00c00f00fc3c3c
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c310ff0ffcfff3f31
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef30bfc230fbc02fc37ccdff37f02
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3cffefcf8cfef3fbffe
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 10279437537
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfcf0f0f3c00c03f030f3f3c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc4f31fff0c31f0c7f31
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbfc200f8c3ef00bf02fc37ccdff37cc2
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3cffefcf8cfef3fbffe
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 15399437537
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1f0c4ffcfff00f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fcffefffbc3f33f8c3ef0fbfcdf037ccdf00bcfe
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 16679437537
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00c03f030f0f3c
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3eff08c3ef0fbf02f337fcdf00bcc2
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffffe33fbcfe3ff8c3f
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 20519437537
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00c03f030f0f3c
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3eff08c3ef0fbf02f337fcdf00bcc2
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffffe33fbcfe3ff8c3f
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 23079437537
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3f3c03f0cfc30f3c3c00c03300fc0f3c
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37ff13037c0d03c7cf1fff3c31fcc43f1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3efc080c2f337fcdf00bcc2
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3f3ffbffe03f8cfef3f803f
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1319477537
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f3f03c3ffc3fff0f00f0f3f0fcfc0f0f0000c3c030fc3c00ff0
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff0fffcfcff00ffcf3ff3c3fc0cff3f0fc0c3f0f0fc00ff0f3fc
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff4fffd0cff4f3fdfcff7f0f103fc400f13c0c7f0313c3c4f0fd
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffc33cf3cffcf3c3ffefc03ff03efc008303e0cff8f0cf
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 7719477537
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3fcf030fc0f3f0fc3c000c00ff03c0f0f33c
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd3c3f4fcfd3cff400f13f0c4f3313fcc40ff1
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3efcf0bffc20c0fbf0c2ff00bf302ffc0bfcc2
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc33ffccffcf3ff30f0fffbf00fff03fff0f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 10279477537
noncomputable def c425tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x58de37ba400000bc6f789400005000d1ba4000a900006894000000000018000000346f1180000008def11800000001a37894
noncomputable def c425tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4cf2d346f1bcccb679bde37bb4000a9346f1bcccb6798de37bb42a679000d1bb4cb679000d1bb42a6798de37bb42a679bde37bb4
noncomputable def c425tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24660638628) c425tlll c425tllr
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1533000d1cb94cf2d00000a996cf2d00000a99000008de23281000a900000281000000000328100000bde2328101533bc6f78e40153301a378e49e5b301a378e44cf2d000068d4000a98def1bcc4cf2d8def1bcc6cf2d8def1bcc6cf2d000068d49e5b3bc6f78e4
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1916642920438732) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xa901a2e9ae00005346f148e000058def148e9e5b5000003026cf2dbc6f75c50152500000302000050000048e000a9bc6f75c54cf2d01a375c56cf2d01a375c59e5b3bde37cb9015338de37cb99e5b38de37cb901533bde37cb9000a901a375c54cf2dbc6f75c5
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x9e5abbde3775f9e5ab8de3775f0152bbde3775f9e5ab000d175fcb6798def16de0152b000d175f0152b8de3775fcb679346f16decb679000066c62a679346f16de6cf2dbc6ee9ae6cf2d01a2e9ae000a9bc6ee9ae4cf2dbc6ee9ae2a679000066c62a6798def16de
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1353692114774446) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2785831753161913) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xbc6f7bde378de3701a378def1346f1000d10000600000), (unpackWindows 9 4 5 0xcb6792a6799e5b3015336cf2d4cf2d000a90000500000), c425t⟩
theorem c425tlll_closed : every (GhostNGram.checkLocal c425M c425S 3) c425tlll.values = true := by
  decide +kernel
theorem c425tllr_closed : every (GhostNGram.checkLocal c425M c425S 3) c425tllr.values = true := by
  decide +kernel
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 3) c425tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24660638628) c425tlll c425tllr (by decide +kernel) c425tlll_closed c425tllr_closed
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 3) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 3) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1916642920438732) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 3) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 3) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 3) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1353692114774446) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 3) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2785831753161913) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 14119477537
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff003fc0cff3f3fc3c3f3f03c0c3f00ff0000c3f0303c0f3f0fc
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff0fff8303e0cffbf03f3fff7f0fd3cff40ff13c0c400f13c3f7f002
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 16679477537
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f6c6f99ac01533be66b000280d1ba4000b7ccee90054c6f99ac0152001a2500001a378940000000060000046f118000013bc46000006677894
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1520000a04a95e677cbc7b5799df2f16f680068d46adf7cceed0a959a37cbc4ade0346ed1ab780d1bb44adf7cceed1ed59a37cbc
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578080639404) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb1bc5238a9280003027b6a0000c08002800048e015399dd7156f69a375e50001788ca056f68000a99015268dd7156f6e6775e5
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b577ccdf7ca9580d17df7b560345f7ca95df337df6adf1be5b392b7cef96ce4ade0019b19ab780066c64adf1be5b39ab7cef96ce
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753865870) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x277cc6f9ccee68def99cef18de203440030000), (unpackWindows 8 3 5 0x6ade95bd6f6bdab2a5602a40028000), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578080639404) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753865870) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 20519477537
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0f0313cff00ffc0fff0f0fc00ff0f03c000c00ff00c3f033fc
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff0fffbf03ffc3fff0020c0f8f3fd03fc4f0fd3fff433fe
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 21799477537
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f103fc430fc000c00ff03c0f003fc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffc0fff0fffcffc33fe3fff7f0020c0f83ffe
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 3879517537
noncomputable def c430tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x294780066c42d2803366f294a00cd9bccd2803366f000019b369400000000600000366d18001520019a5000280cd9a4
noncomputable def c430tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0739a19b3bd001520000a04b9a19b3bd02d2866cef4294a19b3bd0cd2866cef4299a19b3bd0
noncomputable def c430tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24186141648) c430tlll c430tllr
noncomputable def c430tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b677cd1a652033573739480cd5cd2d1e033573405499b35b5a51e000226694780065b5cd1e00196d4b9480cd5cd
noncomputable def c430tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d32d9df34739a3677cd10172d9df344b9a3677cd12d28d9df34694a3677cd1cd28d9df34699a3677cd1
noncomputable def c430tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24216304849) c430tlrl c430tlrr
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81408641) c430tll c430tlr
noncomputable def c430trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x294a00067aea3e20000c08002800048e000ad9b523b39cb677cd1cd32d9df344b9cb677cd1a672d9df344a928000302
noncomputable def c430trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa53266cd37805c99b34de2d3266cd37b39a00cd7ae2d280335eb8b9a00cd7aea6680335eb805a19b37ae
noncomputable def c430trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3524557563822) c430trll c430trlr
noncomputable def c430trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x299c99aba27a53266ae89f34c99aba272e7266ae89c05c99aba272e7266cd37a99c99b34dece7266cd378b4c99aba27
noncomputable def c430trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16866ae8fe99a00cba3fce68032e8ff34a00cba3f000ad9ae89cb4a00cba3fa528032e8fcb9a00cba3f
noncomputable def c430trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546730379815) c430trrl c430trrr
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3525255574750) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2838090972369) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b36cda03340030000), (unpackWindows 18 3 5 0x339cd3392e739a6694c969901739cd299a1734cd294a50b4a00b4a51e02a40028000), c430t⟩
theorem c430tlll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlll.values = true := by
  decide +kernel
theorem c430tllr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tllr.values = true := by
  decide +kernel
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24186141648) c430tlll c430tllr (by decide +kernel) c430tlll_closed c430tllr_closed
theorem c430tlrl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlrl.values = true := by
  decide +kernel
theorem c430tlrr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlrr.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24216304849) c430tlrl c430tlrr (by decide +kernel) c430tlrl_closed c430tlrr_closed
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81408641) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trll.values = true := by
  decide +kernel
theorem c430trlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trlr.values = true := by
  decide +kernel
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3524557563822) c430trll c430trlr (by decide +kernel) c430trll_closed c430trlr_closed
theorem c430trrl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trrl.values = true := by
  decide +kernel
theorem c430trrr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trrr.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546730379815) c430trrl c430trrr (by decide +kernel) c430trrl_closed c430trrr_closed
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3525255574750) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2838090972369) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 7719517537
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc30f3c3c00c00f00fc033c
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c310ff0ffcfff3f31
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef30bfc230fbc02fcf7cfdfff7f02
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffefcf8cfef3fbffe
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 10279517537
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c03f030f00fc
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf1fff3c3103c7cf1
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c432tll c432tlr
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fffef3f8ffe333ff3e0cf8f3e30fbcfdfff7c02f0f8cfe
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14119517537
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffe33ffcfff008c3ef0f7cfdfff4cfe
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 15399517537
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffe33ffcfff008c3ef0f7cfdfff4cfe
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 16679517537
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ffc0ff0ffcf0c40fc33f0c3c00c03f0f0f3cfc
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3ffbffef3ffc3e33fbc02f3f7ffd30fbcfe
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 20519517537
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffe33ffcfff008c3ef0f7cfdfff4cfe
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 23079517537
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3f3c03f0cfc30f3c3c00c03300fc0f3c
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff1f0f7f3d03c7cf1fff3c31fcc43f1
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c437tll c437tlr
noncomputable def c437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3efc0bcc23ff7ffdf0083c2
noncomputable def c437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe33fbcfe0ff8cff
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trl.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trr.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 20519397557
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc003f0000c030f03c3c033f0
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3403cd0cf3430cd3c0c400f103fc4f0cd
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc3ffe300fc303e0ff34ffcdfc00833fe
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 23079397557
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33340f1f0c7f31f3c433c3cf0c3c00c0330f0f3f3c
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f3cfbf3ec0ffcc230f80c2f00bf02330bc3e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1319437557
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031f03c0f03cfc0f000f0000c0c030f00c0c0f0
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc433f13cfc7f0f1003c430f13c3c403f1
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe0c0f8f03efc0fbf0cdfc03430cd3c337f002
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3c330f3cc3ff00ffc3f8300f3c03c030f
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 2599437557
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff0020c0f800f1000c0f03c3c0c430cd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 3879437557
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36172810001785ca0405480002814cd30bc2ee133580066cc0000000ca0533499b0bb800010bc2ee000019b0bb8000000006000548006694015266c2ee0054c2f0bb8
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54b6179c14cd2d85e70405480cd9c12a6603368b669980cda2d4cd20336704002de17a252a67785e894a99b617a25000a0336894002b617a259a66d85e896699de17a25
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320031357337) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26973617852001d785e14800736178522a5c033614a69700cd8522a5cd85e148a9980065b69a6600196da6b980003024cd3785e704a928000302000a000123800700cd852
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54c2f474f4cd30bd1d3c05499b474f000066d1c5c00042f47174cd266d1d3c002c2f04de2a670bc1378a9999b04de9a5d785e14800299b04de9a6666c137a699c2f04de
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727827183698) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22781458881) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1785db0bc2f0336003340030000), (unpackWindows 7 3 5 0x134cca99a66b4cd202a40028000), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320031357337) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727827183698) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22781458881) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 7719437557
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313ccc4fc3c000c00c303c0f0f33c
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fff308303e0f0fbf3020f337f002ff00bf0c2
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 8999437557
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40c313f0c4f3313f0f0f33c000c0f03c030f0f031
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffcc20c0f83c3e0cc0bf3020f337f002ff00bf0c2
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10279437557
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3f0c4f331003c4f33c000c0f03c3f0f0f031
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fff308303e0f0fbf302fc0080c02ff00bf0c2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 15399437557
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33430f13c3c7f0f13c0c7f031000c0f03cfc0f000f1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfcf03efc337f0020c0fbf03e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 16679437557
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36172810001785ca0405480002815cd70bc2ef173580066cc0000000ca0573599b0bbc00010bc2ef000019b0bbc000000006000548006694015666c2ef0055c2f0bbc
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55b6179c15cd6d85e70405580cd9c12ae7785e8b66b9de17a2d5cd60336704ab9b617a2d9ae6d85e8b66b980cda2d000a0336894ab980cda2d000ad85e8b4002de17a2d
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909264281) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b7b617852001f785e148007b6178522ade033614a6b780cd8522aded85e148ab980065b69ae600196da6b980003025cd7785e704a928000302000a000123800780cd852
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55c2f47cf5cd70bd1f3c05599b47cf000066d1e5c00042f47975cd666d1f3c002c2f05de2ae70bc1778ab999b05de9adf785e14800299b05de9ae666c177a6b9c2f05de
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736551336018) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23049894337) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1785db0bc2f0336003340030000), (unpackWindows 7 3 5 0x135ccab9ae6b015602a40028000), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909264281) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736551336018) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23049894337) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 20519437557
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f034f30d00fc4f331003c4f00d3c0c4f33c003f0f03c000c00cf03f0f0fc31
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f00cfc3cfe0f0f830fe0c0fff0c2ff30bfc020f337f002fcc08303e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 21799437557
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2de203368b40003e8f281bc56000266400280cda2501520000a040000003281000000006000548006694bc560019b30000368f281
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2378b68fa5dbc6efa3e344002b68fa5d2de2da3e976f1bb68f8d1016e0336346f1b80cd8d1016eda3e34405bbe8f8d1
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437529000493) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7899b4bbe2de200196da37880065b6000a66d2efa2b980003022de2fa3e976378be8fa5d2a4a0000c08002800048e
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1bd1f47c7016e66d1f1ef1b99b47c7016f47d1f1c00019b4797000b47d2ef8b78d1f4bbe8de347d2ef800051f4797
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437555112894) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736688733) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x147d0cda3e8f6d1e03340030000), (unpackWindows 8 3 5 0xbc6e02de37896f1bc5602a40028000), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437529000493) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437555112894) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736688733) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 23079437557
noncomputable def c450tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf3fc3c3ccf3f03c000c003303c0f0fc3c
noncomputable def c450tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400f13c3c4f331fc0c4fc31ff0c7f331
noncomputable def c450tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c450tlll c450tllr
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f337f0cd0f33430cd3cc37f30d3c337fc0d0f034fc0d3c034fcf1ff3c4300dfc034330d
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f800fe0c3f8333e0f0fbfc3efccf8303e0330bfcc20030bf002ff00bf302fc30bf03e
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfffc3f0f0fcfc3f00cfff03f0c0fcf03fff3f80cfe0f3f8fcfe000fc0c3f
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c450t⟩
theorem c450tlll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlll.values = true := by
  decide +kernel
theorem c450tllr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tllr.values = true := by
  decide +kernel
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c450tlll c450tllr (by decide +kernel) c450tlll_closed c450tllr_closed
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 20519477557
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff0f3fc03ff0f0fc000c0f03c0c3f003fc
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff403fd0cff430fd3c0c400f103fc4f0fd
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc3ffe3c0fc303e0fff4fffdfc00833fe
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1319517557
noncomputable def c452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031003f0c0fcf03f0f03c000c0c03cf00f3f03c
noncomputable def c452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc433f13cfc7f0f1003c430f13c3c403f1
noncomputable def c452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c452tll c452tlr
noncomputable def c452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe0c0f8f03efc0fbf0fdfc0f430fd3c3f7f002
noncomputable def c452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3ff0cffc3f830cf3c33c03cf
noncomputable def c452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c452trl c452trr
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c452t⟩
theorem c452tll_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tll.values = true := by
  decide +kernel
theorem c452tlr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tlr.values = true := by
  decide +kernel
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c452tll c452tlr (by decide +kernel) c452tll_closed c452tlr_closed
theorem c452trl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452trl.values = true := by
  decide +kernel
theorem c452trr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452trr.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c452trl c452trr (by decide +kernel) c452trl_closed c452trr_closed
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 7719517557
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4de200196d537899745b50001370ca0400280cd9a5000aba36694054d1746dc01520000a04054800669400000000600000366e180015265d1b700000003281
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9b80cba472a6eba2e91ca9bae8d8ce000066cdc5c00051b3717000a0001238002b66e48e015266ceee4054d1b3bb92a4a0000c08a9b80cd8ce
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338101941685) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x145d0cba51b33366d9b974680cd5d16032c0030000), (unpackWindows 4 3 5 0x2a6e02a40028000), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338101941685) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 10279517557
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313fcc4fc3c000c00c303c0f0ff3c
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffcf08303e0f0f80f020f3f7f002ff00bff02
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 15399517557
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff0020c0f800f1000c0f03c3c0c430fd
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 16679517557
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f7f002fc0f430fd3c3f7f031003c7f03c000c0f03c3c0c4f03d
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffff0fe0c3fc30fe3c0fbf03e3c3f8f0ff
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 20519517557
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003c40ff10c3f40ffc000c00ff03c0f0f031
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc03ff0cffc33fe3fff7f0020c0f83ffe
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 23079517557
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f40cf13cfc4fff1fc0f0f031000c00f303c0f000f1
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0020fff4fffdffff4f3fd3c3f7f0fd0cff7f3fd
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff80ffe0fff8fffe0cff8f3fe0c0f83f3efc3fbf3fe
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3fffc3fc03ff0cffff3ff
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 103397577
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfe03fbc0230fb0fe30340f1c3c7c3c00c0c3cf0c7c0d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 231397577
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370f133c7cf1f0f3c3100c303030f00f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3f8cfef3fbc3e000bc0230f80fe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 295397577
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcfe000f0fe30f80fe33fbc0dc3c4c0df0c403030f3c3c03c7c02
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 487397577
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb00303fbc0230f8cfe3037c3103c7c3c00c0c3c30c7c0d
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 551397577
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0df034f0df3c7f3103c4c0dfcf3c3c3cf003c00c033030f3c31
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30333fbf3e03fbcfef0fbcc230fbf02f008f020308f3e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 807397577
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3f80fef008c3ec3f8c0d03c70f130c403030f3c3cf0c7c0d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 871397577
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f031fccf0f031cccf3c33c0ccf0f33c00cf0f03cfc0f0c03c000c00330f00f0c33c
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00830c2fcc37330d3cc373002fc037fcf13c0340cf13c3c7f0f13f3c4330d
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf830fe0ccfb303efc0fb333eff30b3cc23f3080cc23c30bf0c20f308303e
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3303cffcfef00cfc0f3cf3fbccfe0f3f80cfe3c3fbf0fe333f8fcfe
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 935397577
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0370f13037c3100c0c3cf0f00f1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfe30f80fec3fbcfe
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1127397577
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3fbc3ef008c3e03f8c0d33c7cf1f0c403030f3c3c03c7c0d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1319437577
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf1f3c7c3c00c303030f3c31
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fef008c3ef0f8cfe
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 2599437577
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c7c0313ccf3c33c0ccf3f33c00cf0f03cfc0f0c03c000c00330f00f0c33c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc34f30d3c034fcf1ff3c7f00dfc3c400f13c3c4c331fc0c40331f0cc40cf1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f8333eff30b3cc23f308303e03308f0c2fc30830c2cc00bf002cc3083cc2
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0f0303cf00ffc03c3c0fff3f83cfe3f3fbf0fe0c3f8f0fe033f8300f
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 7719437577
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0df3c7f3103c4c0dfcf3c3c3cf003c00c033030f3c31
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3f80fe33f800f3cf8c3ef0f80c2f00bf02f30bf3e
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 10279437577
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203c4c0df034c3100c0c3cf0f3c31
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fe00f8c3ef0f8cfe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15399437577
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe30f80fef3fbc0d03c4c0d30c403030f3c3cf0c7c02
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 16679437577
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0df034f0df3c7f3103c4c0dfcf3c3c3cf003c00c033030f3c31
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33fbf3e03fbcfef0fbcc230fbf02f008f020308f3e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 20519437577
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf0c7f3c03f0cfc30f3c3c00c033003c0f3c
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc34ccdffc4c0d03c7cf10fc7c0d
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03f8c3ef0f8f3ef3083c2ff37c02fc0bfc2
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803ff3f83fe3ff8c3f
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 23079437577
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30340f1f3c7c0df0c4f3cfcf0c3c00c0330f0f3f31
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe00ffc3e3cfbcc2fc080c230fbf3e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
