import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c487M : Machine 4 := unpackMachine4 2830887217
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003c00ccceffc8c0ef33b3f2c3c83f2c3c403000c40f103c8ff2
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 2958935217
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd303340cf1003c700f1c33c43330cccc33030000c0303000cc30031
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003cc30f0f33b3cce3000f300e0c33803f233334c0f230fcb30ce
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 2958999217
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8cfd03f70fdf3f703103c7c3000c0c3000c70f1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f003333bccec03fff2303b3f2f3c83f23fcbc0e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 2959015217
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb666bec03b980000a04eef8008cb8000e8cd72e000b4e6bec001dd99cfac00772333eb000000000600000573518001dd39cfac00775733eb0
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b999ae6754003ce7ddb9000f99f76e4ee601199d53b9999ce6b4ee623339ad00019a8ca0400066b9a9d3b9939ce6b4ee657339ad
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003716000f9a8dc5800054653820000beece08eef800071605a15ccd7d40770119afd05a139cd7d416866735f505a08ccd7d40000065382
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dd99ad9dc00b4e7d86f002d99f61bc0774e6b67701dc000183c077233560f01dc0017ec8003cd7d76e77dc000100c077573560f
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83606302) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81255897) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x667d9cfb35f735c8119ae6a8cd6b99a333cce739cf335ce6b00119a8c0018000), (unpackWindows 5 3 5 0x1ddf002c03b80038000), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83606302) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81255897) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 3022887217
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2f0c40f100c003130c70f1
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b003003f0ceffc8c0e0338cce
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 3086887217
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbc3203cb0f100c003103c4c32
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec00cc0ecfc8ff2ffc8cce
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 3150887217
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fcb0f103cb03100c003103c70f2
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00ff33b003303bc0e3338c03
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 3278903217
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200340cdc3340f100c0c3000c70f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 3278911217
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd03cb0f203c70f100c0c3000c40cd
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff338033c0ccc0e3fcbff20038cce
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 3278919217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203370cd03c80f100c0c3000c70f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b033003cc0ecfc8ff2ffc8cce
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 3278935217
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccdc03c40cf1c33c73330c00c40330000c330300ccc000f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f30c3c3ccecf338c033cc03830ce303c803f230fcb30ce
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 3278943217
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb00f130334c0f20ccc73331000c33030c00c400f1
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3cc0333003c030f0333b0ccecc03830cecc338ccce
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 3278951217
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f20ccb3323ccb0f1033403100c0c3003c70cd
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef338ff2ffc83f233cbcf2cfc8c0e
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 3278959217
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcd03cb0f20f373cd00340cdc334fcd
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffce00cf033333bcce3fcbff23038fce
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30f3ccff33c03f30f
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 3278983217
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3d03f70fdf0c40f100c0c3000c70f1
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 3278991217
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03c80f100c0c3000c70f1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 3278999217
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c80fdc3f40f2c0c40f100c0c3000c70f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cccef33b033ffc8c0e0fcb3f23fcbc0e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 3279015217
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x164d32df400005994cb7d0001ce7594df300001dd65564e073a1003759380073934d37cc001ce6534df300000000000c021389000003000000156550c0001ce5594df30
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x76537db391ce3195594d54738c5594d32d1ce31d6534cb400074d37db393a13800037494738c4d34d32d000000003140400006550c5010000195595474738c6534d32d
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127045132616961) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73a100000e160001c000338580000003147020000150c51c0800002df6c7020164156532df405907594cb7d0000132df6d6405904d34cb7d0164194d32df401ce0dd65585
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1ce4d32cc7f0073994cb31fc01ce75954c0f0005934df41bc00166537d06f3a1380000240c01ce00000c0f0000137db587801ce000161320001d32df39b801ce55954c0f
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31764565526) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127045364765525) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x194df4d37d32df00374375965565d65555955d6535594d94d34d34d94cb4d32d95430000c0000), (unpackWindows 6 3 6 0x1ce8400163a13801ce0001c0000), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127045132616961) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31764565526) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127045364765525) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 3279023217
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80f2c3cb0fd00f40fd0ff4ff10fc73f103c403030c0031c3c7ff1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03ffcec0cc0cfcf3bcce0f38c0e3fcbff23338fce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 3279031217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03c80f100c0c3000c70f1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 3342887217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc80f100c003130c70f1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b033003f0ceffc8c0e0338cce
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 3406887217
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbc3203cb0f100c003103c4c32
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 3470887217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fcb0f100c003103c40f2
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33f0cfcceffc8c0e333b033
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 3599015217
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb666bec03b980000a04eef8009cb8000e9cd72e000b4e6bec001dd99cfac00772733eb000000000600000573518001dd39cfac00775733eb0
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b999ae6754003ce7ddb9000f99f76e4ee601399d53b9999ce6b4ee627339ad00019a8ca0400066b9a9d3b9939ce6b4ee657339ad
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003716000f9a8dc5800054653820000beece08eef800071605a15ccd7d40770139afd05a139cd7d416866735f505a09ccd7d40000065382
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dd99ad9dc00b4e7d86f002d99f61bc0774e6b67701dc000183c077273560f01dc0017ec8003cd7d76e77dc000120c077573560f
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83606302) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81255897) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x667d9cfb35f735c8139ae6a9cd6b99a733cce739cf335ce6b00139a8c0018000), (unpackWindows 5 3 5 0x1ddf002c03b80038000), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83606302) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81255897) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 3662895217
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff203cb0f20fc8cf1f3c40f100c0031c3c400d
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ffcec0cf00f0f3b3ce3038ccef338fce
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 3662935217
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f200340f2c3cb0f133c403100c303003c7cf1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfff3b033c03c3cecf38cceffc8c0ef338fce
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 3663015217
noncomputable def c513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c40f1c3c43f000c00f0c3c33f0
noncomputable def c513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80fd0ff7ff10fc73f13fc403d
noncomputable def c513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c513tll c513tlr
noncomputable def c513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef33bff20fcb3f23fc8c0e
noncomputable def c513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3f3bfcec0cc0cf
noncomputable def c513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c513trl c513trr
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tll_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tll.values = true := by
  decide +kernel
theorem c513tlr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tlr.values = true := by
  decide +kernel
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c513tll c513tlr (by decide +kernel) c513tll_closed c513tlr_closed
theorem c513trl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513trl.values = true := by
  decide +kernel
theorem c513trr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513trr.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c513trl c513trr (by decide +kernel) c513trl_closed c513trr_closed
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 3726887217
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c8cf2f3cb0f100c003103c40f2
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0e3fcbff23038cce
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 3790935217
noncomputable def c515tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cc30f3033cc3c330c0cc0c33003cc3cc30c30c0cc30f00c00030c00c0c030030c00330
noncomputable def c515tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1fc3c730f13c3c40cf1f03c700f1303c70f31c30c70331003c430f1
noncomputable def c515tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c515tlll c515tllr
noncomputable def c515tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdc3c3400cdc0c370c0d00c340f0dc00370ff100037fcf1cf3c4fcf1c0fc40c0d
noncomputable def c515tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f2f0fc833f2c0fcbccf200fc8c3f2f03cb0fcd303cb03cdc333403cd03f34ccf2
noncomputable def c515tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c515tlrl c515tlrr
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c515tll c515tlr
noncomputable def c515trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf38fcceff3383cce3c33bf0cecf33830ceccc3b3f0ecc03bf3f233fcbcff2cf03b30ce
noncomputable def c515trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf30c3cf30f333ccccc3330cccc0f3cff38f3cefcf3833ce30f3bc3ceccf38c033
noncomputable def c515trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c515trll c515trlr
noncomputable def c515trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0ff0c3ccf0ff303fc00f3303cc30fcffcccff30ffcc33f3cf3ccc3f3ccfccc00f
noncomputable def c515trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcfc3f3ccfcff0f3f03cf30f3c0fcff333f0ccf3333fc0cfc033cc0cf0333c03cf
noncomputable def c515trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c515trrl c515trrr
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c515t⟩
theorem c515tlll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlll.values = true := by
  decide +kernel
theorem c515tllr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tllr.values = true := by
  decide +kernel
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c515tlll c515tllr (by decide +kernel) c515tlll_closed c515tllr_closed
theorem c515tlrl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlrl.values = true := by
  decide +kernel
theorem c515tlrr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlrr.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c515tlrl c515tlrr (by decide +kernel) c515tlrl_closed c515tlrr_closed
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trll.values = true := by
  decide +kernel
theorem c515trlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trlr.values = true := by
  decide +kernel
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c515trll c515trlr (by decide +kernel) c515trll_closed c515trlr_closed
theorem c515trrl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trrl.values = true := by
  decide +kernel
theorem c515trrr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trrr.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c515trrl c515trrr (by decide +kernel) c515trrl_closed c515trrr_closed
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 3791015217
noncomputable def c516tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff030fc3c3f003fc003f0000c0c0f0f03c303f0
noncomputable def c516tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1ccfc4f3f1fcfc700f1f3fc30031003c433f1
noncomputable def c516tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c516tlll c516tllr
noncomputable def c516tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdfffc7003d003f73ff133fc7cff10ffc4fff1
noncomputable def c516tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c0f2c0ff40ffdc3ff7c0f2
noncomputable def c516tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c516tlrl c516tlrr
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c516tll c516tlr
noncomputable def c516trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ecffc8fff2fffcbcff203fcb0ff233fc83ff2
noncomputable def c516trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f380fcec3f38f3cecc33833ceccf3bf3ce
noncomputable def c516trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c516trll c516trlr
noncomputable def c516trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0c3cf30f33003fffce0ff3b3fce3ff38c033
noncomputable def c516trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3f0fcf33f3fc3cf00f3f03cf30f3c0fcf
noncomputable def c516trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c516trrl c516trrr
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c516t⟩
theorem c516tlll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlll.values = true := by
  decide +kernel
theorem c516tllr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllr.values = true := by
  decide +kernel
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c516tlll c516tllr (by decide +kernel) c516tlll_closed c516tllr_closed
theorem c516tlrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrl.values = true := by
  decide +kernel
theorem c516tlrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrr.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c516tlrl c516tlrr (by decide +kernel) c516tlrl_closed c516tlrr_closed
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trll.values = true := by
  decide +kernel
theorem c516trlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlr.values = true := by
  decide +kernel
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c516trll c516trlr (by decide +kernel) c516trll_closed c516trlr_closed
theorem c516trrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrl.values = true := by
  decide +kernel
theorem c516trrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrr.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c516trrl c516trrr (by decide +kernel) c516trrl_closed c516trrr_closed
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 3854887217
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec03fff2cfc8ff23338c32f0cb0f100c00f100c83f2
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 5198887217
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03fff2333bcce0fcb3f200c00f1c3c4ff2
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 5262887217
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003c00ccceffc8c0ef33b3f2c3c83f2c3c403000c40f103c8ff2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 5518887217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c4cf100c303003c7cf1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf3f3bfcef3383cecf38003
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 5838903217
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f203c70f100c0c3000c400d
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff338033c0ccc0ecfc8ff2ffc8cce
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 5838911217
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff3380330038ff2ffc8cce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 5838919217
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f00cc00f3338ff2ffcbcce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 5838951217
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c3c40cd00c0c3003c70cd
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cf033ffcbc0e0fcb3f23fc8cce
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 5838983217
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcce00cfff2cfc8ff2333b0fd30f40fd03c403030c3c31c3c43f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 5838991217
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033c0cccceffc8c0ef33b3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 5838999217
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f033c03fcceffc8cce00cf3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 5839015217
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcbfff20ffc8cff2f3fcb3ff203fc8c3f2f0fc803f2003f700fdc0fcb0ff2
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033fff380033cff3bcfce0ff38ffcec3f3bf3ce03f3b33cecc33833ce3cf38cfce
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f3fcfcf03f3cc3cff0f3f0fcf00f3cc0cff033c00cfc003cc00fc033f03cf
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 5839023217
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0fdffc40fd0fc83f1cfc40f100c0c30c3c4ff1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33cfceff383ce333bccecf38033
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 5839031217
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf00f3338ff2ffcbcce0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 5902887217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f00cc00f33380cec33bcce3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 6158887217
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f23fc7ff1cfcb0f10fc70f000c00f003c73f1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33ffce00cf3cef3383ce3f3800f
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 7694895237
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380f100c0c3000300cd
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 7694895277
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd003300c00c0c30f0c00f1
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2333bcce0fcb3f200c8c32f0c8ff2
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 7694895337
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380f100c0c3000300cd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 7694895377
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0fc8cce30cbccd00cbc32033700c03c7c3000c0c300030ccd
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 7694895437
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380f100c0c3000f00cd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 7694895457
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c3f20338cce30c40f100c0c3000f00cd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 7694895477
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd00f303c00c0c30f0c00f1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8ccef33b3f230cbc320fc8ff2
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 7694895537
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33cfce0fc8ccec03c3f10cf00f103c003030c0f3000f00cd
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 7694895557
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380f100c0c3000f00cd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 7758903217
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bccecfc8ff203cb0f20fcbff2
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 8270903217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00cc0e3338c0303c800d033403100c0c3003c43f2
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 8398903217
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cc0e333bccecfc8ff203cb0f20fcbff2
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 8590903217
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00ff33b03330cfff2303b3f2c3c83f23fc8cce
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 8910903217
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8c0e033400d0c340f203c40310cc433000c0c303cc03f1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf0333338fcecccf3f3
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 7758911217
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0038cce000c0cd00c0c3003c43f2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 8270911217
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0038cce000c0cd00c0c3003c43f2
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 8398911217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0038cce00cc0cd00c0c3003c43f2
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 8590911217
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c03330cfc33c038cce3fcbff2003bcce
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 8910911217
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce0fc800e0c380f100c0c303cc00cd
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f300cc33303cf00f
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 7694919217
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce003c0cd00c0c3003c43f2
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 7694935217
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc8ccec03c0f100c0c300cc00cd
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 8270943217
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e03c83f230380f100c0c300cc40cd
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c00fc03cf03c00cc03cc0f0c3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 8910943217
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce03c83f2303833103c433000c0c303cc00cd
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 8398951217
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccbc0cd00cc800f1000c03030cc0c000cd
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c30cef00ccf00e0c3cbf0f200fcbf00e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 8590951217
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c803323cccbf332003c400cd000c03030cc0c3c0cd
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc0ccf033fc0cc30ce00fc8f00efc03bc033
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 7758959217
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3033338fcec03c0cd03c43f103c003030c0f300fc03f2
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 7822959217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0c0c0cd00c0c3003c43f2
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 7886959217
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f23c0cb00320c0cbf032c033700f1003373030000c03030003c4c0cd
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0cc00f30c0c0303c0c0c3303cc33b300e0c338c3f200fcb03f20c038c003
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30ccc00), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 7950959217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c303030c00f03343f200c0c3003c4cce
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 8078959217
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3338303c03c0cd00c0c3003c43f2
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 8142959217
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380cd03c83f230c4f3100c0c3000c40f1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f3030338ccec00f0c3
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 8206959217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00ff000c0303fc038f0f200fc830ce030c8f032fc0c800f1000c03030003343332
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 8270959217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0030c0f00f03343f200c0c3003c4cce
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 8398959217
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3333338fcec03c3cd03c40cd33c003030c0f303fc03f2
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 8462959217
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f033c33333383cec03ccf1033433000c0c3003c43f2
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 8526959217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cb30323c0cbf032003c400cd000c03030cc0c3c0cd
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f00cccf333fcccc30ce00fc8f00efc03bc033
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 8718959217
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0ccccce3f3b00f03340f10fc4f3000c0c3003c03f2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 8782959217
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3338333c03c0cd00c0c3003c43f2
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 8846959217
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc830cd033c803f2030c000f1000c030303c0c000cd
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff003ccc0ff303cc0f30c338f0ce00cccc00f
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 8910959217
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc33303cf00f33380cd0fc8f3000c0c3003c4fce
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 7694975237
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf1cfc0c0c3c333303cc0c3000c30300cc30f0
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf0f38fce03f43f2333b00f
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 7694975277
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3033c0c00c0c30f0c00f1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2333bcce0fcb3f2c0c8c32f0c8ff2
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 7694975337
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f43f23338c0c00c0c3000300f1
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 7694975357
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f43f233380f100c0c30303003d
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 7694975397
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc8cce003c0f100c0c3030300fd
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 7694975437
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b00f33f7cfd0fcbc3c03c7c3000c0c3030f00fd
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 7694975457
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f43f2333bc3100c0c3030f00f1
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 7694975477
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec03fc3233f7cfd0fcbc3c03c7c3000c0c3030f00fd
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 7694975537
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c03f03f000c0c303cc0c3c
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cfce03f43f2333b00f
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 7694975557
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380f100c0c3030f00fd
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 7694975577
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0ce333800f03c40fd00c0c3030f03f2
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 7694975597
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3c0cf0fc8ccec03cf3c03c433000c0c3030f00fd
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 7694983217
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f43f233380f100c0c30f0c4c3d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 7758991217
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc0ecfc8ff2ffcbc0e
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 8270991217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cccec00cc0303f43f200c0c3003c4c0e
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 8398991217
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0ecfc8ff2ffcbc0e
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 8590991217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33f038cce3fcbff2303bcce
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 8910991217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce3f383f23038f0e3cc00f100c0c300cc00fd
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f30fc33c3cfcfccff3cccf0f333cf00f
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 7694999237
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc8ccec03c0f100c0c3000300fd
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 7694999277
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f700c3033c3000c0c300033c0c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f333bccec03f3f23fcbc32c0c8c320fcbff2
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 7694999337
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc8ccec03c0f100c0c3000300fd
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7694999377
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f0c03c03f23c0cbf0320c33800fd000c8000c000c03030003c43032
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 7694999437
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc8ccec03c0f100c0c3000f00fd
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 7694999457
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cc0f0338cce003c0f103f403c00c0c3030c43f2
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 7694999477
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3c03c403c00c0c30f0c0c3c
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303c3f2f3f4c32f0c8cce
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 7694999537
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc40f000c0c303cc003c
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cf0fc33cc0f3338fcec03f30f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 7694999557
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc8ccec03c0f100c0c3000f00fd
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 7695015217
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03ccce3f3b30f03f40f10fc4f3000c0c300fc03f2
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 7695023217
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3338fcecc3c3f103f4f3000c0c3003c43f2
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 7695031217
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8cce03c403030c00fd
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 7823039217
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0f0c0fd00c0c3003c43f2
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 7887039217
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccce0f0c00f03f43f200c0c3003c40ce
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 7951039217
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f033ccce0f0f00f03c40fd00c0c300cc03f2
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 8079039217
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cfce0f0f30f0fc80f103f433000c0c303cc0cce
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 8143039217
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03383f203f40f230383313cc4f3000c0c3030c40f1
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3c3c3cf0f3033f3b003c30c00f
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 8207039217
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc803f2033c400fd0c3f4fc3003cc0f030000c030300f0c000f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c3c03cf3303fcc0f33c3c03c33003c3cce0c338f0ce3f33bc00f
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 8271039217
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0f0c0030c0f00f33380fd0fc8f3000c0c3003c4fce
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 8463039217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40fd33f4f3000c0c300cc00f1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3338fce0fcf30f
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 8527039217
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc0fd00c0c3003c43f2
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 8719039217
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcccce3f3b00f03f40f10fc4f3000c0c300fc03f2
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 8783039217
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cfce0fcf30f0fc83f103f4f3000c0c3003c4cce
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 8847039217
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3c0fd0fc8f3000c0c3003c4cce
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 8911039217
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3c0fd0fc8f3000c0c3003c4cce
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 9038887217
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233cbc3103c703100c003130c70f1
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cccef33b003f0380ce3fcbff2303b0ce
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 9102887217
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233cbc3103c703100c003130c70f1
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cccef33b003f0380ce3fcbff2303b0ce
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 9358935217
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f103340f23cc003100c0c300cc0c31
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30fc00f3033c380ce333b0c3
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 9358959217
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380cd03c83f200c4c3100c0c303cc00f1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f3030338ccec00f0c3
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 9359015217
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f230380fd03c43f103c803130c4f3000c0c300fc0f31
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f303c30cfce0338ccec00f3c3
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 9359039217
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c380f203c40fd0fc803130c433000c0c303cc0f31
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f0c30f0f0033338fcecc0f3c3
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 9550887217
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0030338cce300c0f20fc8c3100c003103c4c0e
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
