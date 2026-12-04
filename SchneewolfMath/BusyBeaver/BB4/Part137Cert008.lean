import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c240M : Machine 4 := unpackMachine4 3845435537
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f003fc0f0f0000c3c030303c003f0
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307cffc00307c3fc003f3c0fc00ff00ffc
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc830f20cfc8033203f0433fd0fff40f32
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0fce3ff3803ce0cc380f0e3c338f3ce
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 7685435537
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f03cfc0fcf000fc0c3f0303c0f0f0000c3c03003cc0ccf0
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c307ccfcf0ff3cffcf00f3cf3c33fc3cff03ffc3c0fc
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf20cfc8033203cc830f23ff0433fd0cf040fc10ff043ffd
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cfcce3cf38ffce0fc38ff0e3c038330e03c38f0ce
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10245435537
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fcf3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 14085435537
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307cffc0fff033fcf03f3c3fc03ff0fff03cfc00ff03c3c00030f00c0c0f000fc3c03c
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcf3ce3ff380f0e3c038330e3c33833f203cc830f20fff433c103f0433fd00cc83ff2
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 15365435537
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fff3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 20485435537
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fff3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21765435537
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380fff3c338330e03c38f3ce0ffc830f20cfc803320cff43ffd03cc8f00e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 133331597
noncomputable def c247tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0fc30f0cc00c30000c3c0303c0c3cc30
noncomputable def c247tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc003f030fc0ccf03fcc0c0f0f03c3ccf0
noncomputable def c247tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c247tlll c247tllr
noncomputable def c247tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3c33cf3cf3cc3c33fc3cff0f00f0033c
noncomputable def c247tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0433c13cf04f0c1f0ff3cffc00304fcc1
noncomputable def c247tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c247tlrl c247tlrr
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c247tll c247tlr
noncomputable def c247trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03340f0df3c34030d3ff07c00df3037c30d
noncomputable def c247trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c80f320c3cbcfcdf33343ccdf0f340332
noncomputable def c247trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c247trll c247trlr
noncomputable def c247trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc380f0e0fc38330e0ffc8f00e3f038f30e
noncomputable def c247trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cfcc33cf0cf0c33f338f3ce3ff380cc3
noncomputable def c247trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c247trrl c247trrr
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c247t⟩
theorem c247tlll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlll.values = true := by
  decide +kernel
theorem c247tllr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tllr.values = true := by
  decide +kernel
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c247tlll c247tllr (by decide +kernel) c247tlll_closed c247tllr_closed
theorem c247tlrl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlrl.values = true := by
  decide +kernel
theorem c247tlrr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlrr.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c247tlrl c247tlrr (by decide +kernel) c247tlrl_closed c247tlrr_closed
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trll.values = true := by
  decide +kernel
theorem c247trlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trlr.values = true := by
  decide +kernel
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c247trll c247trlr (by decide +kernel) c247trll_closed c247trlr_closed
theorem c247trrl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trrl.values = true := by
  decide +kernel
theorem c247trrr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trrr.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c247trrl c247trrr (by decide +kernel) c247trrl_closed c247trrr_closed
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 133411597
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f00ff03ffc3c03c3c3c003f0000c3c030303c0f3f0
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd03f07c03df03f4f0c103ff3cffc0030433c1
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff203cc830f20cfc83ffd0cff40ffdf3ff40332
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc33c30cf3c303f0cf3ce0cc380f0e3c338ffce
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14341283597
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01c6d440000e31b51002801c6360000000320101e6000eca678d80006b43cd4000d312787800048c00000000600f3500001809e360001a9007a00038d8
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf3c0009dbf3cf000377bc0038e319da3cf0000de9c0798069c2b000038da8780798071546000118d8e08079800050e000e000e6480038076a4e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x3cf003cc0038000), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1669283597
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1cff00c13307f3c0cf333c3cf30fc
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38cf23f07fc10cc8ff2
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfff0c0cf333fcc3ff380c3330cfc3
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 4229283597
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf04f0c100f07cffcf03f3c3fc00304333c03fc3c03c303c00030f00c000f000fc03f3c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333cf3c33ff0cffce3c338f3ce3c30c330e3c038030e0cfc8033203cc830f20ffc80f0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5509283597
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc3cff0f0fc003f030fc00ff0333c0c0f0f03c00330000c3c03003cc3ccf0
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf040fc10330400c13c30433c1f0ff3c0fcf33f3cf3cf0cf0333c0fcf3cffc
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc38f0ce03c38330e3cc383f0e0ffc83cf20cfc80f323ff0403320c3c8f00e
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f0333cffc33cf0c0fc300c3c0cc33f30c00c33cf38ffce3c30c03c3
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 8069283597
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c03f0cfc333000c30300cc00f0
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cfc3030ccc3f30ffc3
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 9349283597
noncomputable def c254tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c549ebd2f0f153def4bc3c55d7bd2f0f15006f4bc00000000600f1500001803c54000d2f0f150def4bc
noncomputable def c254tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2837bdf8007a00037e0002801bdf80003bd3a9c43c54f4f52f0f15753d4bc000e34ea710003f53a9c4
noncomputable def c254tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036443178172) c254tlll c254tllr
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c7fd4f70c4f1f8d3dc313c7ef4f70c40006a762018fd89ea7ba0000000320101e2000f0a63f63de9ee88fd801a7ba23f60de9ee83c68f4f5f8000a75ef7e001e89ebdf80f1a0d3d7e03c69d4f5f823f675e9ee8
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2749298656) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e3d7bd4f80788def53e01e2f7bd4f80003df8a1e000fa9da2480000df8a1e01e201bd4f8078800050e00013b10e080003df838201e29ebf1440000defc510000f7bf144003f5efc5100000190e080038003892
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e29ea74ac078bde9d2b01e3d7a74ac0788069d2b01e29ee29f80002753b1f01e237a74ac003bdef8e201e29d4ff680038def8e23c7ef4e99380038078a46000fd7e2918f1f8d3a64e3c7fd4e9938003f5ef8e2
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32388085054) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981905) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xea7af4f469ef53a7a7434eb53b27534f5fd7bdef78def00de9ea7af4bde91bd201a40018000), (unpackWindows 4 3 5 0x3c7e03c40038000), c254t⟩
theorem c254tlll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlll.values = true := by
  decide +kernel
theorem c254tllr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tllr.values = true := by
  decide +kernel
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036443178172) c254tlll c254tllr (by decide +kernel) c254tlll_closed c254tllr_closed
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2749298656) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32388085054) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981905) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 10629283597
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c03f0cfc333000c30300cc00f0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cfc3030ccc3f30ffc3
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 11909283597
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233c83c13f07fc10304cc1fcf30fccff3cc1
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30c0030c0c0c3fc3bccef03830e3c3bfce
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30fff0c00f303cf0f
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 14469283597
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1cff00c13307f3c0cf333c3cf30fc
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38cf23f07fc10cc8ff2
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff0c0ff33ffcc3ff380c3330cfc3
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 17029283597
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c03f0cfc333000c30300cc00f0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38ff2ff0433233c8c0e
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff0c0ff33ffcc3ff380c3330cfc3
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 18309283597
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff04cc1f3043c1c3f33fcccf0f3cfcf00c1
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03030fcceff3bc030c38f0e33c8ff2f03bf0e
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff30ffc3ff30cfc3ff0cf3f
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 20869283597
noncomputable def c260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffcfcf30fc0ff3ffc
noncomputable def c260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c260tll c260tlr
noncomputable def c260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce030cf0efc3bcce3fcbc0eff0433233c830e
noncomputable def c260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfffff0c0fff30c3c33f0ccff
noncomputable def c260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c260trl c260trr
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tll_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tll.values = true := by
  decide +kernel
theorem c260tlr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tlr.values = true := by
  decide +kernel
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c260tll c260tlr (by decide +kernel) c260tll_closed c260tlr_closed
theorem c260trl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trl.values = true := by
  decide +kernel
theorem c260trr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trr.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c260trl c260trr (by decide +kernel) c260trl_closed c260trr_closed
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 22149283597
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc3cff030fc3c3f003fc0ccf0f33c0c0f0000c3c030f03c003f0
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0433c1f3ff000c13c307c0fcf33f3cf3cf0cf0333c0fcf3c3fc
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc38f30e0cfc83ff23c0380f320c3c8ffc103f043fc100cc83cf2
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc3033fcf0c33f30cf3c33f338f3ce0fc38ff0e3c338ffce
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 23429283597
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c10ff33fcfcf00fcc3f00c1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f38f0efc38cce3fcbc0e0cc8cf20fc830e
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffc303fccfff30c3c3ff380c3330cfc3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 24709283597
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cff00c13cf3f3cc3f0cc1
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fcceff380c30c38f0e33c8ff2f03bf0e
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cfc3ff0ccff
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 453331597
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4e13952de558001da0000d1704e13832de558074cc79544b441d330b7952d11384e44b795601d33114512d1074cc00344b441d33034512d1000002de6171c0000000000c0074cc000003001d33000032d1074cc55144b44
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1c00d171a400000d145c690001d12de613474e12de55c390001c32de6134000754b7984d0000185c8100474da2de551700000000031004001a5514517000068345145c0001a4514517000769e55145c001d30000dc31
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111672578416) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74c3451311801d345144c460074de617848800000d171a1e00001145c687801d300344c460001c00034c480000451707020074c000030380000003107020001d545171a401d379545c690000172041c08000761721312
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74d544b78cc01d37952de330074c344b78cc00007985c8030074c00cb78cc01d34512de330001d54514dc800070d1453720001d14514dc8000755171a4e0074de5513118000700371a4e1d384b798397801d379571a86
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2007177120838) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1158962281) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x152de44b7832de2de61e6172de55e5515514514510d14400d17952d544b4512c344b0032d85c80000c0000), (unpackWindows 4 3 6 0x1d38401d30001c0000), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111672578416) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2007177120838) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1158962281) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 8261283597
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f03f0cfc003cccc00f000c30300cc30f0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f040c13307cc1fcf30fc0cf333c3cf33fc
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0ff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccfff0c30f330fcc33f0cf0f
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 21061283597
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13ff3ffcf3f03fccff00c1
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0ff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcfffff0c33ff30c3c33f0cf3f
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8389283597
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307ffc0304cc1c3f3cfcccf0f3cfcf33fc
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33830e3c3bf0e33c8ff23f07fc10ccbc0e
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3fcfff303cccf3f3cc0cf
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 21189283597
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f303cf0f30fcc3c03f000c303003c33f0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07ffc0ff33fc3ff00c1
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce3c3bf0ef33bc0e0cc8cf23fc830e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffff3f3cc3f33fcccff
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8581283597
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f03f0cfc003cccc00f000c30300cc30f0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f040c13307cc1fcf30fc0cf333c3cf33fc
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cf333fccff03cf0f3fcfff3303ff0f
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14981283597
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01c6d440000e31b51002801c6360000000320101e6000eca679d80006b43cd4000d312797800048c00000000600f3500001809e760001a9007a00038d8
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf3c8009dbf3cf200377bc0038e319da3cf2000de9c0798069cab000038da8780798071546000118d8e08079800050e000e000e6480038076a4e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x3cf203cc0038000), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 21381283597
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c1cff0ffcfff0cc1
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fc3bcceff3830e33c8ff2f038f0e
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fccff3ffcccff
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2309283597
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fccfc303c03f30f000c303003c03f0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 4869283597
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f000fcf03f003f0000c3c030303c00ff0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f04f0c10cf043ffc0cff00ffcf3ff000c1
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ce0cc380f0e3c3383ff203cc830f20cfc8f00e
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff33ffcc03f303f38ffce3c3ccf3f3
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 6149283597
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc03fc3c03cf03f0c0f0000c3c030003c003f0
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc833c103f04f0c1f3ff03ffc0030403c1
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf380f0e3c338f00e0c3c833f20ffc8330e
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3cfff3000ccf0f33cfcc000f
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 8709283597
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffcfcf30fc0ff3ffc
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce03ccf0efc3bcce3fcbc0eff0433233c830e
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfffcc0cff3cc3f33fccccf
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 11269283597
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 12549283597
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fc1ff043323307cc13ff3ffc03043c1
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0330ccccf3fc3bccef03830e3c3bfce
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30fffcc00f303cf0f
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15109283597
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfccfc303cc3f30f000c303003c03f0
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f307ffc0ff33fc3ff00c1
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 17669283597
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc303cc3f30f000c303003c03f0
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff043c13f04cc13ff3ffc0307cc1
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc38ccef33830e33c8ff2f038f0e
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 18949283597
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c1cff0ffcfff0cc1
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcceff3bc330c38f0e33c8ff2f03bf0e
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fccff3ffcccff
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 21509283597
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 22789283597
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc13c30433c10fff033fcf3ff000c1f03f00ff0f00f0c0f0000c3c03000fc3c3fc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcc0fff3c3ccf3ce3ff38f3f303c38f00e0cc3833f203cc830f20ffc8f0ce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 24069283597
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fcc3c03f000c303003c33f0
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f04fc1ff04cc13ff3ffc0307cc1
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cefc38ccef33830e0fc8ff2f038f0e
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffffcc3ff3ffc3f3ff38cf3f3ccff3
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 25349283597
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1093331597
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff0f00f3c3f003fc0cff0333c003f0000c3c030303c0c3f0
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10ff04f0c100f0433c1f0ff3cffcf3cf3c0fcf33f000c1
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e03c3833f20ffc8f00e03cc830f20cf343fcd00cc83cf2
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc0cf33f3ccf3f33cf38ffce3fc38f0ce3f338f0f3
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1093411597
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd0cf040fc1003040ffcf3ff0f0c1f03f00ff0f00f0c0f0000c3c03000fc3c3fc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33cfcc0ff33ff38f0ce3cf38f0f30cc383ff23c03830f200cc80f320cfc80f0e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 8901283597
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cff00c13cf3f3cc3f0cc1
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcceff380f30c38f0e33c8ff2f03bf0e
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fccff3ffccccf
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21701283597
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1cff0ffcfff0cc1
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3bc0e0cc8cf23fc830e
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 8483217
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03833233c8c3200c30010307c32
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 78883217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ff3233cbcf20ccb33200c00c1c304f32
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 142883217
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2f03bf32ccc8f3233cbc32c0c8c32c30403000040c100c8332
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 206883217
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b00333c8f32fccbcf20cc8c32f0cb0c100c00c100cb332
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 270883217
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00333cbcf2f03b3323ccb0c100c00c10ccbf32
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 398891237
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400c00c0c30f0c300c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f038f32f334332cccbf32
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 398891257
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3040cdc33700c0007c3000c0c3000300c1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ff3233cbcf20ccb332c0c8c32f0c8f32
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 398891277
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd003300c00c0c30f0c00c1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 398891297
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cc103370c10c3330c0304cc1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e33cbcf2f038f32f334332cccbf32
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033c3bf0e000c303
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 398891337
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c3323337ccd33cb00c0307c3000c0c3000300cd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 398891357
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c01f0040c1003300c00c0c30f0c0001
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0ef0380030cc8cf200c8c32f0c800e
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 398891377
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccf2f03bc3200c8c320cc8ccd03040cd003003030c3c30c033ccd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 398891397
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000c30030c3c8f00e0000c00c10c334000c000c0f030300300332
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 398891437
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033403c00c0c30f0c303c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f038f32f334332cccbf32
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 398891457
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0f30fcc003cf0c033000c303030c3330
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c1ccf0c013c070c1
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bcf2003b00e3ccbf32f334332ccc8cf2
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c30c0f303030c003cc38f0efc3b003
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 398891477
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 398891497
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f3cbc0ec00ff320ccb3323cc8cf2
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 398891557
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f30733cc0f033c0304f30fcc3c3000c0c300cc003c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3fc3b003cc0fc0e0c383323337ccd33c8f0e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 398891577
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038cf20cc80f2f3c8ccd03040cd00f003030c3c30c0f3ccd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 398891597
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0f334c33c003040cc13ccc0c03c000c0f03000cc0033c
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c30c30330fccc33cc3bc0030c3c83cf23c03bc0c3
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 398899217
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340c1c307c3000c0c30000400d
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00ff3233cbcf20ccb332c0c8c32f0c8f32
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 398907217
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccdf3340cdc304cc1f3070cd
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3b00ef03bcf23ccbf3233c800e
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033c3bf0e000c303
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1678915217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff03b003003ccf2ccc8f32fccbcf2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 14478915217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff03b00300fccf2ccc8f32fccbcf2
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
