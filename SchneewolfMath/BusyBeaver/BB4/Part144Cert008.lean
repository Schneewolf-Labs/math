import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c698M : Machine 4 := unpackMachine4 223748457
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203cb0f233cb332cf34c320cc8f32
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3ce3fc80cec33b3ce
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 415748457
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0ccf3c333f0cffc33330cfcc00c30000c33030cf0c330f0
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3338030333f3433320fcc8c0cd33334cf31330c4c331003c4c3cd
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 479748457
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f300313030f0c3333f3033c3c3000c0c303cc0ff0
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cdcc340cdc3373f100340f130c7331c3c700d
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c3c8cf20fcb3323cc8c3200cb0320cc80f2
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030f3b3cecc380cec338003
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 543748457
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34032cc340cdc3c73f1c0370cd
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383f2cfc8ff203cb0f20ccb3323cc8cf2
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cf38003033b0ce0f3b003
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 607748457
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c03030fcc80cce0000cc3cd33f34c0cd33cc400f1333343332
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 735748457
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ccc3fc3ff03033f3033c3c3000c0c303cc3cf0
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f3730d03370cdc3c73f1c0c733103c700d
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb0f233c83f2ccc8f323f34c320cc80f2
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330f3b3cecc380cec338033
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 799748457
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150000dc56934000371501500000a0693400002810000000ca06f49800040c01ee01ba8b2682800018000000000600a828000180000a0001032edb806ea2c
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1eee5c1b4eedbb9706d33de8372e139b7a0dcb84e0000e5c0e0c0000dcb816000a01b9688f768dcbbc16de8000e6e40038dcbbc16dda372ef06f49806e5a2
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063541291449) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xdc372c0018000), (unpackWindows 12 3 5 0xbb6e03ddb7a1ef4bd26dbb4f76d2680150001c0028000), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063541291449) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 863748457
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc0fce00ccc0cce0cfc83ff200f3830f2303343332300c40030cc0c0300c003c43cf2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1055748457
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c330f0033c33330000c33030cf0c33f30
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334cf0d30334cc0d003c403f130034c30d
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc00ce03338333233f3430320f0c83f32
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1119748457
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0cd003c4c0f1033c4330cccc30300c000c33030cc030c031
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf333303338ccce00ccc0cf200fc83332333340332cccc80ff2
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 1183748457
noncomputable def c708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c708tll c708tlr
noncomputable def c708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203cb0f233cb332cf34c320cc8f32
noncomputable def c708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3ce3fc80cec33b3ce
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c708t⟩
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tll.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tlr.values = true := by
  decide +kernel
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trl.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trr.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1247748457
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3033380333033cc00f130334300c000c33030300c43332
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1327748457
noncomputable def c710tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c3c0cf0cfc333000c303030c0f30
noncomputable def c710tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3330f0c3033c0ccc33f0c
noncomputable def c710tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c710tlll c710tllr
noncomputable def c710tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c70313f33fcc00c4331
noncomputable def c710tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc034ff1f3c43f1cfc7ff1
noncomputable def c710tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c710tlrl c710tlrr
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c710tll c710tlr
noncomputable def c710trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0c8c32f0cb3cd03370cd0f34032
noncomputable def c710trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f23ccbf3203c8cf2
noncomputable def c710trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c710trll c710trlr
noncomputable def c710trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfeffc80fec3fbcfe
noncomputable def c710trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c710trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c710trrl c710trrr
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tlll_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tlll.values = true := by
  decide +kernel
theorem c710tllr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tllr.values = true := by
  decide +kernel
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c710tlll c710tllr (by decide +kernel) c710tlll_closed c710tllr_closed
theorem c710tlrl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tlrl.values = true := by
  decide +kernel
theorem c710tlrr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tlrr.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c710tlrl c710tlrr (by decide +kernel) c710tlrl_closed c710tlrr_closed
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trll_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trll.values = true := by
  decide +kernel
theorem c710trlr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trlr.values = true := by
  decide +kernel
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c710trll c710trlr (by decide +kernel) c710trll_closed c710trlr_closed
theorem c710trrl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trrl.values = true := by
  decide +kernel
theorem c710trrr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trrr.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c710trrl c710trrr (by decide +kernel) c710trrl_closed c710trrr_closed
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 2607748457
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf20fc8f3230c8332ccc80f2
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333f3fe03fb0fe0ff8c0f
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 7727748457
noncomputable def c712tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c3c3300c303030c33c0ff000c0c303cc000c
noncomputable def c712tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0370f10fc73f10cc73313f30031c0c40f1
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c712tll c712tlr
noncomputable def c712trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb3323cc80f2cf34c3203370cd0f34332
noncomputable def c712trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccfc3f83fecfc8ff203fb3fe
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c712t⟩
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tll.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tlr.values = true := by
  decide +kernel
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712trl.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712trr.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 9007748457
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cd003700d03c70f1cfc430d
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f2c3c8cf20ccb33200cb03230c8f32
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c3fe3fc80fec3fb3fe
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 15407748457
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033400f13c3c7f0f1fc030c031000c330300c033c031
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfffcfe0ccfcf33f033f83cfe0ccc8f332fccc8fcfe
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 20527748457
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f30f0c03330cc33c0ff000c0c303cc0c0c
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d033400dc03430d03c70f13f33031ccc73f1
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb3323cc80f2c0c8c320f373cd00c8332
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccffc3f83fecfc8ff203fb3fe
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 21807748457
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf20fc8f3230c8332ccc80f2
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33ff3fe03fb0fe0ff8c3f
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 23087748457
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf20fc8f3230c8332ccc80f2
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33ff3fe03fb0fe0ff8c3f
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 127748457
noncomputable def c718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f30f0c03330cc33c0ff000c0c303cc0c0c
noncomputable def c718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400dc03430d03c70f13f33031ccc73f1
noncomputable def c718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c718tll c718tlr
noncomputable def c718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8332ccc8f3200cb032c3343cdcf34c32
noncomputable def c718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3fe0f0f3c303fb0fe0fcb3f23fc83fe
noncomputable def c718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c718trl c718trr
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c718t⟩
theorem c718tll_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tll.values = true := by
  decide +kernel
theorem c718tlr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tlr.values = true := by
  decide +kernel
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c718tll c718tlr (by decide +kernel) c718tll_closed c718tlr_closed
theorem c718trl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718trl.values = true := by
  decide +kernel
theorem c718trr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718trr.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c718trl c718trr (by decide +kernel) c718trl_closed c718trr_closed
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 191748457
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203cb0f233cb332cf34c320cc8f32
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fe3fc80fec3fb3fe
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 255748457
noncomputable def c720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c720tll c720tlr
noncomputable def c720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203cb0f233cb332cf34c320cc8f32
noncomputable def c720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fe3fc80fec3fb3fe
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c720t⟩
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tll.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tlr.values = true := by
  decide +kernel
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720trl.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720trr.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 447748457
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a330a2ed300ecc28bb4c0000b9b1c50a8c8e0bb4c03b2382ed30002800040c000ab9990300002e6618000000000600a8280001800000b9b0600002ae6c40c
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d9b0070a2d466c38528b40544173c99015145cf26519b0070a2d0001330ca040004d8328103b34a2ed3005400002810000000ca040540003815
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724996504396) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280705a22a3238517680545173cb1001d45cf2c40000e0b996766d4a528b40544173cb1466d0a528b5d9b4294a2d466d4a528b40074173cb1
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d173623000145cd8ec054528b9e6001d4a2e798000417330303b34a51768054428b9e62a330a517680ecc2945da2a334a51768007428b9e6
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63499748826) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034487085613) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5294852838528b9c17300e0b9b2945c28b1c16b9980018000), (unpackWindows 6 3 5 0xec9519001c02a00028000), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724996504396) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63499748826) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034487085613) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 511748457
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f330313030f0c3333cf03fc0f3000c0c3033c3ff0
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdcc340cdc3373f1c0340f1ccc4f31c3c430d
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c3c8cf20fcb3323cc8c3200cb0320cc80f2
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 575748457
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd0f373cdc03730d03c70f1cfc40cd
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c723tll c723tlr
noncomputable def c723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfb3f23fc833ec3c8cf2ccc8f3203c83f2
noncomputable def c723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c3f83fecffb0c3
noncomputable def c723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c723trl c723trr
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723trl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723trl.values = true := by
  decide +kernel
theorem c723trr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723trr.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c723trl c723trr (by decide +kernel) c723trl_closed c723trr_closed
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 639748457
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0300f0c00030fcc80cfe0300cc3cd33f34c0cd33cc400f1333343332
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 767748457
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc4c031330c430cc0c0303c0c0f33333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc00fe033f833320c0c83c320fcc8c3cd30334cccd30c3400f130034cc0d33c34cfcd
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 831748457
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc034cf31003c4cc310c0303c0c300c4c331
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f343ccd30f3430cd0cc343f0d30334cccd
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00f3033cc033e0fcc8003e030f80cfe
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 1087748457
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43fcc300c4300c000c3303003fc033cc
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f32033f8cfcd30334cccd30f343332
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 1151748457
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f803f330334cccd0ccc8c031003c4300c000c330300cf300ff1
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 1215748457
noncomputable def c729tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c729tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c729tll c729tlr
noncomputable def c729trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203cb0f233cb332cf34c320cc8f32
noncomputable def c729trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fe3fc80fec3fb3fe
noncomputable def c729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c729trl c729trr
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c729t⟩
theorem c729tll_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tll.values = true := by
  decide +kernel
theorem c729tlr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tlr.values = true := by
  decide +kernel
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c729tll c729tlr (by decide +kernel) c729tll_closed c729tlr_closed
theorem c729trl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729trl.values = true := by
  decide +kernel
theorem c729trr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729trr.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c729trl c729trr (by decide +kernel) c729trl_closed c729trr_closed
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1279748457
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3332033f803f3300c400f1000c330300c030c0cd
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 1283108457
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf003c4c0cd0ccc8030c000c330300c030c031
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 2627108457
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3300c303030c33c0ff000c0c303cc000c
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccc40f1c3c70313330fcc00c4331
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3343cdcf3730d003700d0c340cd
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc30ccc3033cf3230c8332ccc80c3
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 2691108457
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0373f100340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ccc3033c0c3ccc8f32c30cc3200cb0320f3730d03370cdcf34332
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 2819108457
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dcfc400dc0370f10cc733103c43f1
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c0c8c320ccb3cd03370cd0f34032
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00f030f0c3330f00f
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 2947108457
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b8bd6b5ac02a3a386b1f3b8b8075ac00001afb1c53b8b8003ac0ee2e3ad6b00002800040c000baf990300006be618000000000600a8280001800001afb0600002ebec40c
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8956b0d2d03a55ac34b4a890eb0d2d01510d7fa640090070d2d03a43ac34b40007cc32810001f60ca0405400002812a3b586b1f00eed61ac7c0000000ca040540003815
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64036646012) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11dc56b0be977715ac2fa51dc0eb0be9477001c2fa5ddc0070be977703ac2fa5ddc0eb585d47715ad6175ddc007585d001d0d7fac51dc007585d47703ad6175ddc56b585d
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54560b977001d582e5dc002c35f62300010d7cc0c0000e0b91700010d7d8ec0ee8eb05e22a3b5ac1788007561afca0000386bf28054561afca2a3a3ac17880eed6b05e2
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671548834) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22619225777) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x435fac34386ab5a8eb500eb5ac07580070d7d9af980018000), (unpackWindows 8 3 5 0x3ba5475ddc23b8001c02a00028000), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64036646012) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671548834) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22619225777) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 3011108457
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc4c031330c4300cccfc33ff00f0303cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c00c30330c0f32030c833320fcc8c3cd3333403cd03c34cf31003c4030d30334cfcd
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 3075108457
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c0ccf0fcc803320ccc800c333f34cccd30f340f0d003c4030d303340c32
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 3139108457
noncomputable def c738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33700d0c3730d0fc73f1ccc40f1c3c400d
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c738tll c738tlr
noncomputable def c738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc030c0cf32000f00330c8332cf34032c0cb332
noncomputable def c738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c30fcc3c0cf330c00f3c0c0c3c30f00f
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c738t⟩
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tll.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tlr.values = true := by
  decide +kernel
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trl.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trr.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 3267108457
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c370f1c0c733103c73f1
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032c3343cdcf37032
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf3fcc80f3c3cfcf3
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 3459108457
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cd003700d03c70f1cfc430d
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf32fcc80f3f0c833200cb03230cb332
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf0ff3ccc0ff03ff0f
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 3587108457
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310cf303fcc0c03333f0cffc03c0ccf3c33f30cc3c33c30000c33030cccc003f0
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0fcc800f3030c8c3cd33f34333230334030d03c3400f130cc4cf3103fc4cccd
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 3651108457
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd33cc400f100fc4cc310c3303ccc300c4c331
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd33c34c0cd33334c30d03034cc0d00c340f0d
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0fcc800f30033c3c32000c83032030c83332
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 3715108457
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ccf03fc83f3200fc800f3030c8c3cd33f34c0cd00c340f0d333343332
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 3779108457
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc373f1ccc40f1c3c400d
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ccb3323ccb0320f373cd00c8c32
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 3846308457
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c030e0033c33323033430320003803f1300c400f10c0300030cc0c000f00c330c00d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 3849508457
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf30334333200c38c031000c330300c03000f1
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 3862308457
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c73ff0cf3c333f00c0333330cfcc00c30000c33030cf0c330f0
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380ccf0ccc83f3200c38cccd30f3400f130cc4cf3130334cfcd
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 3881508457
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30337c0cdc03c430f1cc3c4c031f00c4300c000c330303c03000f1
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccfcf33f0ccf3333fcccfc0cf8c33ecccc8f33200cf80ccf
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 3884708457
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f2000f8f0320c0cb30320ccc800f1c03c4300c000c33030300c4c0cd
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f03cf0c33c0ccfc333c00cfc033c033e300f8303e003f8c0cf
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 3894308457
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0003c330f0033c33330000c33030cf0c33f30
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31300c4cc3130cc430cccffc0300c0f0303ccc
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f34c30d00fc4c00d33034cf0d
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00cf80f3e0033c003e0f0c833320fcc80c3e
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 3897508457
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f1ccc30c031003c7300c000c330300c030330c
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333f033e0333f3332333c4c0cd0ccc8033e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 5187108457
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030c3fc000cc0300f033c033000c0c303cc03f0
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f10cc733103c4fcc00c4ccc3c300cc0f33031
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8332cf34032c0c80cdc33430d003700dcc343cd
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c3c3003c30f030f0c33cc80030c0ccc3
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 5251108457
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dcfc400dc0370f10cc733103c43f1
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332cf3403203370cd0f37032
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003c30f033ccc30c0c0c3c30c3c3
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 5379108457
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3000c303030f332cf34c320cc8f32
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0cfc33c30f0f0c00fc03f30f
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 5507108457
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4c0f1ccc30c031003c4300ccc0300330000c33030c0cc0330c
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ccf3333c030fc0c3c0ccf0cccb3332c33c4ccf13033400c3
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 5571108457
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf31003c4300c300c403310f3c033f0000c330300c3c03ff0
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0333c03c303f0c030f03cc800c300f340fcd0ccc80cc3
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 5635108457
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0ccf0ccc800c30330c00f130334300c000c33030300c40332
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 5699108457
noncomputable def c758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c758tll c758tlr
noncomputable def c758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c0030ccb3323ccb003
noncomputable def c758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00fc30ccc30f0f00f
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c758t⟩
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tll.values = true := by
  decide +kernel
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tlr.values = true := by
  decide +kernel
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trl.values = true := by
  decide +kernel
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trr.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 5827108457
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cdc3c73f1c0c733103c700d
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c759tll c759tlr
noncomputable def c759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0330ccc0f3ccc8f3230cbc320ccbf32
noncomputable def c759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc03c30ff3cc3f3003f30f
noncomputable def c759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c759trl c759trr
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759trl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759trl.values = true := by
  decide +kernel
theorem c759trr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759trr.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c759trl c759trr (by decide +kernel) c759trl_closed c759trr_closed
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 6019108457
noncomputable def c760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc33fccb3323cc8033f0cb3cd30cb0cdcc340cd0f34332
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c760tll c760tlr
noncomputable def c760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f3fcc3f3cfcfff333cc0f3c3ccf330ccf333fccfcf3
noncomputable def c760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3ff0f033f30ff03c30f3c3f0cf
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tll.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tlr.values = true := by
  decide +kernel
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760trl.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760trr.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 6147108457
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0333c333203fc4c0cd003cc33cc300c403f0000c330300c03000f1
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 6211108457
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003400f100fc430cc000c330300c030c031
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c00f30c0c83332000cc000f
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 6275108457
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0333c00f300fc80ff203fcc00f130334300c000c33030300c43332
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0x3300), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 6339108457
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccc0f3c3ccf3230c8332ccc8033
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3c30fcfccff3003c0cf
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
