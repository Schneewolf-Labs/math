import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c428M : Machine 4 := unpackMachine4 767697257
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9b4e73a35a528001e8f409b00efa35a5280002876d4a0000a1d026cf9ce8d694a0000201046c00008040049dedb64000000006000088000b2c001339b6d900000003201
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x294200003828d880000e0ad4a4e73a4d4da8f9ce93694a4e73a4d4da939ce93536a1df3a4da528f9ce93694a1df3a4da52803be936d4a00efa4db52877ce936d4a3e73a4d
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334124247613) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9b1df39d2a528f9ce74ad4a1df39d24da803be74a94a1df39d24da877ce7480001dedcc6a52803be74811b0007792a528001de4ad4a0007792000139b729ad4a00ef9d2
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x136e520c000000b8930012f9cdb68004ce736da0000f6e520d36a4e739d2026d39ce74a94a4e739d24da8f9ce74809b3e739d2b52939ce74800880ef6da
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112306162130) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ce6f9ccef980ef9cda77b40038000), (unpackWindows 8 3 5 0x46c04d936a5a94a52800440048000), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334124247613) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112306162130) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 767705257
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13e0000201025e7ab79f12f79eade7c7bde7ab79f1fcb8007e6c000000006000098000e2c4f2e001f9b00049e2de7c
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4f8001e24afcc000038200080001639efe00f5c35e5f8000307409e00f1c354bf803d70d67c20000382
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fcb80f56f2e5f8001eb8800980f16f24f2e03d5bc92fe1eadfde000078b7f39fcc0007dd602787ab7f79efe1eadfde
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bdf56fdfcc097d5bf7f34bdf56fdfcdefe00fbbe30000002e64c09e00fbbe34bf803eef8c004d5bf7f3
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73135235) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1360430923206) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a80f13d5a78b40038000), (unpackWindows 13 3 5 0x72fc04f8f7f12fe013c7f2e9e5c009bdef4bde04bc0048000), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73135235) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1360430923206) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
