import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3241M : Machine 4 := unpackMachine4 15396621497
noncomputable def c3241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fdfc3f403fd0c3f40ff1fc0f4f0fdfc0c4f3fc3fff3f030000c0f0303c3f000f1
noncomputable def c3241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff0fffbf03e0cffbf03f0c0fbfffdfc0083ffdfcff40ffd3fff4f03e
noncomputable def c3241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3241tl c3241tr
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3241t⟩
theorem c3241tl_closed : every (GhostNGram.checkLocal c3241M c3241S 2) c3241tl.values = true := by
  decide +kernel
theorem c3241tr_closed : every (GhostNGram.checkLocal c3241M c3241S 2) c3241tr.values = true := by
  decide +kernel
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 2) c3241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3241tl c3241tr (by decide +kernel) c3241tl_closed c3241tr_closed
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 15396781497
noncomputable def c3242t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fc303e00ff7f0020cff800f103fc4f0fc000c0f030fc0c430fd
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3242t⟩
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242t.values = true := by
  decide +kernel
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 15397101497
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f403fd0c3f40ff1fc0f4f0fdfc0c4f3fc3fff3f030000c0f0303c3f000f1
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffffffffc0fc33fe0fffbf0fffc0c8fffdffff40ffd3cff7f3fd0fff4303e
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 15397261497
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbf03f00ff7f0320c0f800f103fc4f0fc000c0f030fc0c430fd
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 2) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 15397421497
noncomputable def c3245t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbf03f00ff7f0320c0f800f103fc4f0fc000c0f030fc0c430fd
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3245t⟩
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245t.values = true := by
  decide +kernel
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 15397901497
noncomputable def c3246t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fefc0fff0320c3f403fd0c0fbf031003c4f0fc000c0f030fc3f00ff1
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3246t⟩
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246t.values = true := by
  decide +kernel
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 15398061497
noncomputable def c3247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd3c3f7f03d0c3f7f0fd003c4fffcfc0c4f0fc000c0f0303cff00ff1
noncomputable def c3247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f0cff83ffefc3fffffdfc0c83ffdfcff40ffd3fff4303e
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3247t⟩
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tl.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tr.values = true := by
  decide +kernel
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 15398381497
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd3c3f7f03d0c3f7f0fd003c4fffcfc0c4f0fc000c0f0303cff00ff1
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfffffff3c3fc3ffefc0fff0ff0c0fbfffdfc0c83ffdfcff40ffd3fff433fe
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 2) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 2) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 2) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 16675501497
noncomputable def c3249tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040000f2f28101679db6390059bf6d8e48d66fdb6392359e76d8e40166000e39177480001808d6601e62f00548000180000000006022b300001808d52000060235980038e4
noncomputable def c3249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23598f3b6c50166dcedb16359e5fb6c5ace23cbf6b4059e5fb6c501663cedb1671a8003ca58aee000f2967158003b99000001e5e540006db9795000a000f294b388f2fdad
noncomputable def c3249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57864833) c3249tll c3249tlr
noncomputable def c3249trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x271a800048e8aee000123a7158000302ace3b6e775671580797dd000a0001238b388079dd5ace201e7754002e76dccd000afdb733671abf6dccd9c6b9db7334b38edb9dd5
noncomputable def c3249trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b38b73bab7ace2000eb9eb388f3bab7ace397eeadcb388f3bab72ce2dceeadcb38800058face2000163e71a80799ee000bb6e66fa71a8f2f9ee9c6bb6e67b8b38e5fbab7
noncomputable def c3249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671586750) c3249trl c3249trr
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429264574149) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b9d8f3bcbf7b6e403c8f2fcedafdb40018000), (unpackWindows 9 3 5 0x45779c6b1acc059d6712ce338ac0028000), c3249t⟩
theorem c3249tll_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tll.values = true := by
  decide +kernel
theorem c3249tlr_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tlr.values = true := by
  decide +kernel
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57864833) c3249tll c3249tlr (by decide +kernel) c3249tll_closed c3249tlr_closed
theorem c3249trl_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249trl.values = true := by
  decide +kernel
theorem c3249trr_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249trr.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671586750) c3249trl c3249trr (by decide +kernel) c3249trl_closed c3249trr_closed
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429264574149) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 16675661497
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc7fff103fc43ff1cffc4c031f00c4f0fc000c0f030fc3f000f1
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fefc0fc303e0cff8f3fef0ff73002cc3f403fd30ff7f002
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 2) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 2) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 2) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 16675821497
noncomputable def c3251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc430fdc3fc7cff13ffc400f1c03c4f0fc000c0f030fc3f00ff1
noncomputable def c3251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbf03f0c0f833feccffb0002f000bc3fd00ff703fd0000bf002
noncomputable def c3251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3251tl c3251tr
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3251t⟩
theorem c3251tl_closed : every (GhostNGram.checkLocal c3251M c3251S 2) c3251tl.values = true := by
  decide +kernel
theorem c3251tr_closed : every (GhostNGram.checkLocal c3251M c3251S 2) c3251tr.values = true := by
  decide +kernel
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 2) c3251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3251tl c3251tr (by decide +kernel) c3251tl_closed c3251tr_closed
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 16676461497
noncomputable def c3252tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100003cbca04059e76d8e48d679db639235980178e40166000e3900599b6d8e40000000060005480001808d660002e623599b6d8e4
noncomputable def c3252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59df3b6c58d677cedb1635980db6c50166dcedb16359b73b6c52ce2001b6b6b388006dad000001e5e540006db9795000a000f29405980db6c5
noncomputable def c3252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57864833) c3252tll c3252tlr
noncomputable def c3252trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e000a01e66f8b3882f9dd5ace20be775671580003029c6a005f334b38edb9dd59c6a6db7334002e76dccd9c6b9db7336b38edb9dd5
noncomputable def c3252trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b38df3bab7ace2000177cb38b73bab7ace2dceeadcb38df3bab72ce2000163cb3880dbab79c6a001a7ba71aedb99ee9c6a0be67bab3880dbab7
noncomputable def c3252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786143678) c3252trl c3252trr
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699849933) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbe76dcec06d82f9db7201e400be76d36da00180018000), (unpackWindows 7 3 5 0x138d635980b3ace259c40028000), c3252t⟩
theorem c3252tll_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tll.values = true := by
  decide +kernel
theorem c3252tlr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tlr.values = true := by
  decide +kernel
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57864833) c3252tll c3252tlr (by decide +kernel) c3252tll_closed c3252tlr_closed
theorem c3252trl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252trl.values = true := by
  decide +kernel
theorem c3252trr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252trr.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786143678) c3252trl c3252trr (by decide +kernel) c3252trl_closed c3252trr_closed
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699849933) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 16676781497
noncomputable def c3253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03ffc008303e0cff80ff10c3f4f0fc000c0f030003c403fd
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3253t⟩
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253t.values = true := by
  decide +kernel
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 16677101497
noncomputable def c3254tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06359df6d8e401679db6392359e76d8e48d66000e37005980038e4000000006022b3800018001520000600059df6d8e4
noncomputable def c3254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23598efb6c52ce201df6b6b388077dad01663bedb167158003b9d0000dcbca0400000797950001b6e5e540028003ca5
noncomputable def c3254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15921793) c3254tll c3254tlr
noncomputable def c3254trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800048e2ce3b6e7756b38edb9dd59c560000e08002e76dccd8d66dcedb14002df6dccd9c6b7db733671ae76dccd
noncomputable def c3254trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b38b73bab72ce23beeadeb388efbab72ce2dceeadcb38800058f000bb6e66fa71a80779ee9c6bb6e67bab38800058f
noncomputable def c3254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671586750) c3254trl c3254trr
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24082888389) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x373b1df7b6e403c8077cedb7db40018000), (unpackWindows 8 3 5 0x9c6b1acc059d6712ce338ac0028000), c3254t⟩
theorem c3254tll_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254tll.values = true := by
  decide +kernel
theorem c3254tlr_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254tlr.values = true := by
  decide +kernel
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15921793) c3254tll c3254tlr (by decide +kernel) c3254tll_closed c3254tlr_closed
theorem c3254trl_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254trl.values = true := by
  decide +kernel
theorem c3254trr_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254trr.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671586750) c3254trl c3254trr (by decide +kernel) c3254trl_closed c3254trr_closed
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24082888389) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 16677261497
noncomputable def c3255t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbf03f00ff7f0320c0f800f103fc4f0fc000c0f030fc0c430fd
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3255t⟩
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255t.values = true := by
  decide +kernel
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 16677421497
noncomputable def c3256t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fefc0fc03fdfc0c8303e003c40ff1000c0f0303c3f030fd
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3256t⟩
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256t.values = true := by
  decide +kernel
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 16677901497
noncomputable def c3257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbf03f00ff7f0320c0f800f103fc4f0fc000c0f030fc3f030fd
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3257t⟩
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257t.values = true := by
  decide +kernel
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 16678381497
noncomputable def c3258tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf2f28101679db6392359e76d8e40000000ca0405980038e40000000060005480001808f6e000060235980038e4
noncomputable def c3258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x271ae76dccd0166dcedb16359b73b6c5000b9db73340598f3b6c5000001e5e540006db9795000a000f2963598f3b6c5
noncomputable def c3258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57864833) c3258tll c3258tlr
noncomputable def c3258trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edb99be000a000123a71e8000b9e000a01e66fab388079df5ace3b6e775671e8003cdd2ce201e77d67158000382
noncomputable def c3258trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b38b73bab72ce23ceeadeb388f3bab72ce2dceeadcb388007eaf9c6bb6e67b8b38800058face2000163eb388007eaf
noncomputable def c3258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687173630446) c3258trl c3258trr
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771195903445) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdcec79dedb900f39db40018000), (unpackWindows 8 3 5 0x9c7b38d635980b3ace259c40028000), c3258t⟩
theorem c3258tll_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258tll.values = true := by
  decide +kernel
theorem c3258tlr_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258tlr.values = true := by
  decide +kernel
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57864833) c3258tll c3258tlr (by decide +kernel) c3258tll_closed c3258tlr_closed
theorem c3258trl_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258trl.values = true := by
  decide +kernel
theorem c3258trr_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258trr.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687173630446) c3258trl c3258trr (by decide +kernel) c3258trl_closed c3258trr_closed
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771195903445) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 20515341497
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc03fd0c0f833fe003c40ff1000c0f0303c3f030fd
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 2) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 21795341497
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd0cff40ff10c3f4f0fd3cff0fffc000c0f0303c3f000f1
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff03ffc3fff3ff0c0f833fe03ff43ffd3fff43ffe
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 2) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 2) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 2) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 23331341497
noncomputable def c3261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdffc73f13fc4cfdc3c7ffc03c7c3c00c3c30f3f03f1
noncomputable def c3261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc03000f003f0ffcfe3ff8c3e3ff7ffd33fbffe
noncomputable def c3261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3261tl c3261tr
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3261t⟩
theorem c3261tl_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261tl.values = true := by
  decide +kernel
theorem c3261tr_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261tr.values = true := by
  decide +kernel
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3261tl c3261tr (by decide +kernel) c3261tl_closed c3261tr_closed
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 23651341497
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f7cfcfff0c3c00c3c30f0f00f1
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3ff3f8ffe30f80fe33fbffe
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 24291341497
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0cfc3f33fc3fe3ff8cfefff4c3ef3fbffe
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 24483341497
noncomputable def c3264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f833fe0c3f403fd03ff4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c3264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff03f0ff03f3c3fcf3ff
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3264t⟩
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 2) c3264tl.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 2) c3264tr.values = true := by
  decide +kernel
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 2) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 24547341497
noncomputable def c3265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fe0c0f803fe0c3f400f103fc403fd0fff033fc3cff030fc000c0f0303c3f0fffc
noncomputable def c3265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0ffffc3fc30ff3c3fcf03f0fff80fc3fc0fc03ff
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3265t⟩
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 2) c3265tl.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 2) c3265tr.values = true := by
  decide +kernel
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 2) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 25123341497
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd0c0f833fd0c3f403fd03ff4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffff03f0fff80ff33c3fcf3ff
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 2) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 2) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 2) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 25187341497
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0cff80ff10c3f403fd3cff0fffc000c0f0303c3f000f1
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff03fcff03f3c3fcf3ff
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 1763341597
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fcfff30fcccf3f3cf3f3ff0c0f3f3000c3c30f3c3c3c
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccc333f8ffe3f0cffd30f8cfd0fc433d0ff4f3e
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 1827341597
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c70fcf3f33fc3fc303c00c3c3033c3c3c
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccc33f0cccf0cf8cfe33f43fd30f8ffe
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 8995341597
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccfe3ff8ccf3ff4c3e0cf4cfd0ff4f3e
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 10275341597
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cfcfff0ff000c3c3033c3c3c
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333c33e33f43fd30f8cfe
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 23076301597
noncomputable def c3272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcfcf0cfc3ff3cf0ffc033000c3c30fcc3c3c
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0ff8ffe33fcc3e3cf8ffd33f43fd0f08cfe
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3272t⟩
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  decide +kernel
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 23077901597
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe0ff43f230f83fe
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 35349237
noncomputable def c3274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfd30f83fe33300f100c3c30c0330f1
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3274t⟩
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  decide +kernel
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 1315989257
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb00f3308c3e0ffb0f1c0f4ccc00c3c3003c4cfd
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 7715989257
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdccf40fd03c4ccc3f3303df3c0f30fcc3c3000c0c300cc3ff0
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cf3cf8fc230f8cc2cff4ffd0f083fe
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 20515989257
noncomputable def c3277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc3cf3030cc0ffc0fff03c33033f03cfc030f0000c0f0303c3c00ff0
noncomputable def c3277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff433fd0c3f403fd30ff7c03d303f40ff13ff3000f1300f7c0fd
noncomputable def c3277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3277tll c3277tlr
noncomputable def c3277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f803fe03f083fc23ff08f0c20cf083ffd33ff7cffd0c308f3c2
noncomputable def c3277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff30fffc3ff03ffcc0fff03fcc03f03ff83ffef00fc03ff
noncomputable def c3277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3277trl c3277trr
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3277t⟩
theorem c3277tll_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tll.values = true := by
  decide +kernel
theorem c3277tlr_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tlr.values = true := by
  decide +kernel
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3277tll c3277tlr (by decide +kernel) c3277tll_closed c3277tlr_closed
theorem c3277trl_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277trl.values = true := by
  decide +kernel
theorem c3277trr_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277trr.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3277trl c3277trr (by decide +kernel) c3277trl_closed c3277trr_closed
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 21795989257
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1c0f7ccc00c3c3033300f1
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefffbc3e330bcc230f83fe
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 23075989257
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc230f83fe03c703d00c3c303330cfd
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 1316789257
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1c0f73f1c3c43f13fc70313333cccc3c0030f0c00f0f0300f1
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f00ffff800f0c3f3fef3f83fe30f8c02330bcc233f8ffe
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 2596789257
noncomputable def c3281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc230f83fe03c703d00c3c303330cfd
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3281t⟩
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  decide +kernel
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 7716789257
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4fcc03c703df3c3ff000c3c30fcc0ccc
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0ff8cc233f73fd3ff4fc2
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 8996789257
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf70fd00c40f1c0f7ff03333f3000c3c30f3c0fcc
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc3e3cf83fe3c08cc2cff4ffd3008fc2
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 15396789257
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cf1c0f4cfdf3300f100c3c303330cf1
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fef308c3ef0f8ffe
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 16676789257
noncomputable def c3285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc230f83fe03c703d00c3c303330cfd
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3285t⟩
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  decide +kernel
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 20516789257
noncomputable def c3286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15393b3593559e4ecd64015203b35913a7b32b85c9e9eccae17355980ecd649e9e000e170007800385c4e9e000e173559800018000000000600054800018000007664600007b32b85c
noncomputable def c3286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9d3327ab1acf4cc9eac4a9d0007ab103e07664eb74f81d993adacf4001eac74f8000038d000a000ee940003323281d56676657a0000000328103e00000e34002b32bba5
noncomputable def c3286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22713832936) c3286tll c3286tlr
noncomputable def c3286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x780076424e9e001d9093aa9d9999e4eaa000267a7aa800099e9eaa76666780029d9948e000001dde5a7aab32bbcd9eaa000ef353aab32bbcd000a00012380006577796
noncomputable def c3286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9d64eccbfacf593b32feb3d00eccbf000003b32fca9d00eccbf000193b32feb3d00777d62a7595ddf5a7a7b327642001ecc9d9093a7b3276422a7401ddf5ab3d65777d6
noncomputable def c3286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725022561858) c3286trl c3286trr
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1351438318541) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b3393b0076332b664e001c0018000), (unpackWindows 11 3 5 0x159e8a9d4f554eabaace7a7a74f001e02a40028000), c3286t⟩
theorem c3286tll_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tll.values = true := by
  decide +kernel
theorem c3286tlr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlr.values = true := by
  decide +kernel
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22713832936) c3286tll c3286tlr (by decide +kernel) c3286tll_closed c3286tlr_closed
theorem c3286trl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trl.values = true := by
  decide +kernel
theorem c3286trr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trr.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725022561858) c3286trl c3286trr (by decide +kernel) c3286trl_closed c3286trr_closed
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1351438318541) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 21796789257
noncomputable def c3287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4fcc03c703df3c3ff000c3c30fcc0ccc
noncomputable def c3287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e0ff8cc233f73fd3ff4fc2
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3287t⟩
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tl.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tr.values = true := by
  decide +kernel
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 1317589257
noncomputable def c3288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c4cf1f3c4ccc00c3030f0c3ccc
noncomputable def c3288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff8ffefff8c3ef3f4cf2f3cbc3e
noncomputable def c3288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3288tl c3288tr
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3288t⟩
theorem c3288tl_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tl.values = true := by
  decide +kernel
theorem c3288tr_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tr.values = true := by
  decide +kernel
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3288tl c3288tr (by decide +kernel) c3288tl_closed c3288tr_closed
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 10277589257
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf230f83fe03c703d00c3c303330cfd
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 14117589257
noncomputable def c3290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffe30f8cf2f3c83fe33f40f1c0f4ccc00c3c30f333cfd
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3290t⟩
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  decide +kernel
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 20517589257
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230f83fe03c703d00c3c303330cfd
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 21797589257
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf230f83fe03c703d00c3c303330cfd
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 7718389257
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ccc3f300f1fcc3cf000c3c300cc3ff0
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e3cf83fe3ff4cf2c3f4cfdcff4ff2
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 8998389257
noncomputable def c3294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f83fe33c8cfdcff4ff2c0f433103c4ccc00c3c303f330fd
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3294t⟩
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  decide +kernel
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 14118389257
noncomputable def c3295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf230f83fe03c703d00c3c303330cfd
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3295t⟩
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  decide +kernel
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 15398389257
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf230f83fe03c703d00c3c303330cfd
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 16678389257
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3233c8cfdc3c703df3f7cccc0c7c0c00c3c3033300f1
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcfff3fe3ffbcfe30f8cfe0ffbffe
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 3875989277
noncomputable def c3298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4ccc00c0c30f0c00f1
noncomputable def c3298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0ffb3fe033f03ecf08fc200f8c3e
noncomputable def c3298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3298tl c3298tr
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3298t⟩
theorem c3298tl_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tl.values = true := by
  decide +kernel
theorem c3298tr_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tr.values = true := by
  decide +kernel
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3298tl c3298tr (by decide +kernel) c3298tl_closed c3298tr_closed
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 7715989277
noncomputable def c3299tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x52eff12f5278000069a5ea552120c3ba0000026280000680000cc1100052e0cd2f52787390e8000001800000006979e1e18000000000001800005120000006001a6048000001800000018979e1e18
noncomputable def c3299tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x6aab7470ba7ed87391e8007868ba2dacae0f0d1c2d0b6b2bd1c3470b406aab60f0ba7ed81aaa0ba7f8aa2f1541a985d58bec8000068006697a21541a80000a62901aaa080066aa2f2dacae00003c2d0
noncomputable def c3299tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1892330067076) c3299tlll c3299tllr
noncomputable def c3299tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x30a01000002f3c3c28040001ae9fe25f38830ee83c2ea3d820c3bb470ba8f601aaadd168bd64d154172001b45f385505c80004f24b15417385d47c92c1aaad8368bd64d154173868b45f38
noncomputable def c3299tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x82e7251c3469bd46aa820da2f9ae51aaa0d168be6b960b9c80f0d1a6f5000029a5ea509740000b897a9425d0034c00000c8894000000cd2f2a35000003fc4bca8d60b9c8000034e75
noncomputable def c3299tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 687194972709) c3299tlrl c3299tlrr
noncomputable def c3299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 130120296599495400) c3299tll c3299tlr
noncomputable def c3299trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0xd3000000120e00000000644685800000697950c0200000625e5430080000a00000120e003556174fe4db5541860001397751aaa0bab17e1d4555b58001e18b5d556d661a3862d755418785d479775
noncomputable def c3299trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x6aab7470c56cb2556d60006d2baf800d54ff12f82a600006ba7f2672a86aab60f0c56cb2000068006451189541a800003486a000029a5e78b8f80000b8979e2e3e82e72000000e93800d540cd2f82a6
noncomputable def c3299trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 50811968022) c3299trll c3299trlr
noncomputable def c3299trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x154173868d39d9283512000000503d5418785d58bb7e5506a6174fd962954172001a79d921aaa0ba8f2dcc3a0b9c80f0ba7b1e5506180002aeb1800d54d17cdb7061aaa080272dcc3a0b9c9470ba7b1e
noncomputable def c3299trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x82e6751c345a53d55b6d868e17517003676174ff149e0b99c0f0d1694f8351903c2eac3fe0d465470bab0ff000030334bcf15c0000cff12f3c5782e6700000da27d55b6c001e17517
noncomputable def c3299trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 233371343205447) c3299trrl c3299trrr
noncomputable def c3299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 96182633254661822) c3299trl c3299trr
noncomputable def c3299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 30021203010881361) c3299tl c3299tr
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 7 0xe9fe2c34708007870bab1470d107868e1751f0ba7f470ba0785d61a2d000368ff12fa2d178368bc19a5f897a934bd4e25e78d2f3c0019a000098000280000600000), (unpackWindows 12 3 7 0x82e720d556d541a8aa0c31aaa0aa82e555b58006aa0034c0000340000a00000), c3299t⟩
theorem c3299tlll_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tlll.values = true := by
  decide +kernel
theorem c3299tllr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tllr.values = true := by
  decide +kernel
theorem c3299tll_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1892330067076) c3299tlll c3299tllr (by decide +kernel) c3299tlll_closed c3299tllr_closed
theorem c3299tlrl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tlrl.values = true := by
  decide +kernel
theorem c3299tlrr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tlrr.values = true := by
  decide +kernel
theorem c3299tlr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 687194972709) c3299tlrl c3299tlrr (by decide +kernel) c3299tlrl_closed c3299tlrr_closed
theorem c3299tl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 130120296599495400) c3299tll c3299tlr (by decide +kernel) c3299tll_closed c3299tlr_closed
theorem c3299trll_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trll.values = true := by
  decide +kernel
theorem c3299trlr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trlr.values = true := by
  decide +kernel
theorem c3299trl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 50811968022) c3299trll c3299trlr (by decide +kernel) c3299trll_closed c3299trlr_closed
theorem c3299trrl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trrl.values = true := by
  decide +kernel
theorem c3299trrr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trrr.values = true := by
  decide +kernel
theorem c3299trr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 233371343205447) c3299trrl c3299trrr (by decide +kernel) c3299trrl_closed c3299trrr_closed
theorem c3299tr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 96182633254661822) c3299trl c3299trr (by decide +kernel) c3299trl_closed c3299trr_closed
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 30021203010881361) c3299tl c3299tr (by decide +kernel) c3299tl_closed c3299tr_closed
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 16675989277
noncomputable def c3300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4ccc00c0c30f0c00f1
noncomputable def c3300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff3fe03fcc3ecf08fc2c0f83fe
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3300t⟩
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300tl.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300tr.values = true := by
  decide +kernel
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 20515989277
noncomputable def c3301tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15319c66a1ae480719a84d9201c66a000680719a84d92000060000046719980000000060005480001806b92000060005480719a8
noncomputable def c3301tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ae4ce33b446b9238ced113648e33b44015338ced113648003b444d9319c66a0006c6719a86b92000ed100548e33b44
noncomputable def c3301tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848117762472) c3301tlll c3301tllr
noncomputable def c3301tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c9b0003aa5000a000ea940d70003aa52a6c000ea940000003281001a000dd500068e33754001b38cdd500004e33281
noncomputable def c3301tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c9b4e33aa5000b38cea940d74e33aa52a6d38cea95c9b0e33aa5000a38cea940d70e33aa52a6c38cea96c9b0e33aa5
noncomputable def c3301tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3065264487077) c3301tlrl c3301tlrr
noncomputable def c3301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1332729822020) c3301tll c3301tlr
noncomputable def c3301trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a01d54eac9b000048e000001d5a580004675696000a00012380d7000048e000038cead40004e33ab5000119d4c09c9b000048e
noncomputable def c3301trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c9b46714ce035d19c5338a9b46714ce726d19c533ac9b00714ce035c01c5338a9b00714ce726c01c5338002c6714ce
noncomputable def c3301trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1818711354) c3301trll c3301trlr
noncomputable def c3301trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd500038d72a54000e35dc9500038d7b254000e35dae4c67555a6b9201d5569364807555a015319d5569364c67555a
noncomputable def c3301trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd54e338d72a5538ce35dc954e338d7b25538ce35c0d50e338d72a5438ce35dc950e338d7b25438ce35c0034e338d7
noncomputable def c3301trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820197591) c3301trrl c3301trrr
noncomputable def c3301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683276634) c3301trl c3301trr
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3065346472613) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x27198e338ce201c40018000), (unpackWindows 10 3 5 0x2c9b39362a6c06b8006a6c96b9202a40028000), c3301t⟩
theorem c3301tlll_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tlll.values = true := by
  decide +kernel
theorem c3301tllr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tllr.values = true := by
  decide +kernel
theorem c3301tll_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848117762472) c3301tlll c3301tllr (by decide +kernel) c3301tlll_closed c3301tllr_closed
theorem c3301tlrl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tlrl.values = true := by
  decide +kernel
theorem c3301tlrr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tlrr.values = true := by
  decide +kernel
theorem c3301tlr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3065264487077) c3301tlrl c3301tlrr (by decide +kernel) c3301tlrl_closed c3301tlrr_closed
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1332729822020) c3301tll c3301tlr (by decide +kernel) c3301tll_closed c3301tlr_closed
theorem c3301trll_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trll.values = true := by
  decide +kernel
theorem c3301trlr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trlr.values = true := by
  decide +kernel
theorem c3301trl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1818711354) c3301trll c3301trlr (by decide +kernel) c3301trll_closed c3301trlr_closed
theorem c3301trrl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trrl.values = true := by
  decide +kernel
theorem c3301trrr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trrr.values = true := by
  decide +kernel
theorem c3301trr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820197591) c3301trrl c3301trrr (by decide +kernel) c3301trrl_closed c3301trrr_closed
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683276634) c3301trl c3301trr (by decide +kernel) c3301trl_closed c3301trr_closed
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3065346472613) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 23075989277
noncomputable def c3302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4ccc00c0c30f0c00f1
noncomputable def c3302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff3fe03fcc3ecf08fc2c0f83fe
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3302t⟩
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  decide +kernel
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 1316789277
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd3ffc7fff103fc7f0cc003c43ff10c330c3f0f0fc0f030000c3303000fc0f0cc
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0f0fc3cff0ffcff833fe3cff80f0f0c0f8c03ef00f8f3c20c3f433c2fcf0803fe
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 2) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 2) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 2) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 7716789277
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccc003c73ff03fcc333f00c3333c303f0c0f030000c33030030c33f30
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe03c3c3c3e0c0f8cc3e33cf833c20ff083cfd0c3f4ccfd33ff4c03e
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 2) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 2) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 2) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 8996789277
noncomputable def c3305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f400f1303f400310c3303ccc030c733f0cfcc0ff30cf0c00030cc0c0f0303f0c33ff0
noncomputable def c3305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c000f0303ccf3e330f83c3e00ff8c03e0cf083fc20f0083cfd33ff430020fc08303e
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3305t⟩
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 2) c3305tl.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 2) c3305tr.values = true := by
  decide +kernel
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 2) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 16676789277
noncomputable def c3306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff80f3f0cf08c03e0c0f800f1303f4f030000c330300c33030fd
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3306t⟩
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306t.values = true := by
  decide +kernel
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 21796789277
noncomputable def c3307tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xd00e7174c001ad00e7174c035c70000374c6b5c70000374c0000d0000374c000b7000738a803537000738a871dc7000001800000000000180000a700000180035c7000001806b537000738a8
noncomputable def c3307tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x500e719dd001a900e719dd001ad1cd554b9035ad1cd554b96b5ad1cd554b96b8ee0000399d001ae0000399d000001cd552816b5ad00e7174c0000000003281000050000399d0000d1cd554b9
noncomputable def c3307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59017160759116) c3307tll c3307tlr
noncomputable def c3307trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x35c70007353a6b5c70007353a001ad1ce336a6035ad1ce336a66b5ad1ce336a60000000073696000001ce336966b8ee0000038e6b5a900e719dd000050000038e001ae0000038e0000d1ce336a6
noncomputable def c3307trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6b5ae00e6aa9f0000000e6aab76b5a900e6abd6001ae00e6aa9f035ae00e6aa9f0000500e6abd6001a900e6abd6001ae000733c6035ae000733c66b5ae000733c6035a900e6abd6
noncomputable def c3307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55835047226) c3307trl c3307trr
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 58999980890589) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x7300e7100e6a0000300000), (unpackWindows 15 4 5 0x6b5ae035ae001ae6b8ee6b5ad035ad001ad0000d6b5a9035a9001a96b5c7035c70000500000), c3307t⟩
theorem c3307tll_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307tll.values = true := by
  decide +kernel
theorem c3307tlr_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307tlr.values = true := by
  decide +kernel
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59017160759116) c3307tll c3307tlr (by decide +kernel) c3307tll_closed c3307tlr_closed
theorem c3307trl_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307trl.values = true := by
  decide +kernel
theorem c3307trr_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307trr.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55835047226) c3307trl c3307trr (by decide +kernel) c3307trl_closed c3307trr_closed
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 3) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 58999980890589) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
