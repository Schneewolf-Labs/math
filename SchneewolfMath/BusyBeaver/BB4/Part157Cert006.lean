import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c692M : Machine 4 := unpackMachine4 1055068997
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc8c032330c830cd00fc4300d0f0343ccd
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cf30330f0cccf0e30038cc0e30c383033
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf3cf3ccfcf3f330cccf33330fccf30f3
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 1071068997
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0f33400f100fc4300d03330c3cc000c00cf030330cfcc
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcc3f33cc3cf3cf3cc0cc0333300f8c33e33cf83333
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 1077468997
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033f003fc03cf0000c030f0033c003f0
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3430cd0f3340ff10333000f100fc4300d
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c694tll c694tlr
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccf303300ccc0ffe00ff8c3fe33ff80cfe003f8c0fe300f80fcd0ff34c03230cf8ccfe
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1087068997
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33403f10c03430cd0333003cc000c00cf03033000f1
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30cccc0f330c3cf3033300f8c33e33cf80333
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1039069037
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70fc03c70f1c3c0c3c00c3c3003c00fc
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0cb00e00ccccd3fc7ff13037ccd
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 1055069037
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c333034ccdc0cb0fc03c4c3c00c3c3003f30f1
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1077469037
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1c3c43f1c3f0c3c03f00f13fc03f0cfc0cf000c3c30f3c3ff0
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3f343cdcf34ccdffc4c0df337fcd
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1087069037
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03e30cccf33337ccd03c70f13037032
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1029469137
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1c3c43f10ff00fcc3f00f1ffc33f03fc30f000c00f00fc003c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f3b3ce033b032c03b0ce3f343cdcf34ccdffc4c0df337fcd
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1032669137
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40fcc3f0ff000c03f0cfc3ff0
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ff1ffc43f1f0c40f1c3c73f1
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c701tll c701tlr
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3cecf380ce003b00ec3380323f37fcd0f340cd3337ccdcf37032
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1035869137
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c33b00e03383cec0cbfcd00cb3cdf3343cd3f3400e
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1048669137
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3103f30fc30c4ff000c03f0cfc3ff0
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f1ccc4f31fcc70f1
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f37c0d3fc7ff13034ccd
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380ceff37032c03b0ce
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1051869137
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337ff13034ccd0fc73f1fff00f1c3c4ff1
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c0c8c32cf34fcdff37c32
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cf38c33033b0ce0f3bc33
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 1055069137
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff000f1033f0ccfc30ff03ff0003f003f0000c00cf00cfc0c0fc
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc80fcd0ff34c0320c3343ccd03fc4300d0f03433cd
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce0c0cc03ce30f380fce33c38c0ce30038cc0e30c38ccce
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcf3f33cc3cf3cf3ccccc0f330f0cf3c330cccc3f33
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1061469137
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f10ff33fc3ff30f1
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ccd30340cdc337ccd
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1064669137
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7c3103c43f1c3f3ff003f33f000c03f03fc0c31
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83feff373cd3f37ccd3034ccd0f37032
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 1067869137
noncomputable def c708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff1ffc4c0dc3c43f13ff3ffc03c73f1
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c708tll c708tlr
noncomputable def c708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc32c0f8c3eff370320f373cd3f34c32
noncomputable def c708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fec3f8cfef3fb3fe
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c708t⟩
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tll.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tlr.values = true := by
  decide +kernel
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trl.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trr.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1077469137
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c70fc03c43f1ffc33f03fc3cf000c0cf00fc00fc
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83feff373cd3f37ccd3034ccd0f37032
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1080669137
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f1c3f3ff003f33f000c03f03fc00f1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83feff373cd3f37ccdf034ccd0f37032
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1087069137
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c03f0cfc3ff0
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc43f1fff00f1c3c73f1
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0cb03e03f8fcdf3343cdcf37fcd
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3cff8c3333cc3f3
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 1029469157
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0cb00e3337ff13037ccdcfc70f10fc70fc00c00fc03c4ff1
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 1032669157
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f0c40f1c3c403100c00fcc3f0c31
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c038ccd3fc7ff13037ccd
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 1035869157
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf032c03bccd3034ccd00c8ff10fc73f103c403003f30fcc3c7ff1
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1039069157
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00e00cfccdffc4c0d3337032
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1045469157
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c40fcc3f0c3000c3030f0c00f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30cfccdc0c800e03370cdffc4c0df034ccd
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1048669157
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4c3100c00fcc3f3c31
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c038ccd3fc7ff13037ccd
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 1051869157
noncomputable def c718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc33f3cfc00c00fcc3f03fc
noncomputable def c718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f37ff10fc73f13fc4c0d
noncomputable def c718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c718tll c718tlr
noncomputable def c718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300eccc8f32fccbc32ff3703230c8332
noncomputable def c718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c718trl c718trr
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c718t⟩
theorem c718tll_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tll.values = true := by
  decide +kernel
theorem c718tlr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tlr.values = true := by
  decide +kernel
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c718tll c718tlr (by decide +kernel) c718tll_closed c718tlr_closed
theorem c718trl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718trl.values = true := by
  decide +kernel
theorem c718trr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718trr.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c718trl c718trr (by decide +kernel) c718trl_closed c718trr_closed
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 1055069157
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc43cfc30ff000f1303f030fc000c00cf0003f0ccfc
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c803cd3cf34c0323c3343ccd0c0343c0d0c334fccd
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf333800cef03380ccef3038c30e3003bc00e3303bc30e
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf33333cccf30f3cf0ccfc33cc0ccf0330f0cc0333
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 1061469157
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70fc00c0c3003f00f1
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c803ec0f8ccd30340cdc337ccd
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1064669157
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4c3100c00fcc3f3c31
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c0f8ccd3fc7ff13037ccd
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1067869157
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3334ff10fc73f1ffc7cfc03c70fc00c00fc33f30f1
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc0fec0f8c3ec3fb03230c8fcd0f373cdff37c32
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1071069157
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0cb03e3337ff13037ccdcfc70f10fc70fc00c00fc03c4ff1
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1077469157
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c70fc03c43f1ffc33f03fc3cf000c0cf00fc00fc
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83feff373cd3f37ccd3034ccd0f37032
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1080669157
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c00fcc3f30f1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c0f8ccdffc4c0df037ccd
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1087069157
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c03f0cfc3ff0
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc43f1fff00f1c3c73f1
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0cb03e03f8fcdf3343cdcf37fcd
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3cff8c3333cc3f3
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 2306269177
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0370f133c7cf103f30fc00c3030c0f00f1
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccfcfc8ff233cbcf20fcbff2
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 3586269177
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc8032c034c0d03c403003f30fcc3c7032
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 9986269177
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c3700d303430d03c70f100c00fcc3f000d
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f2c0c80f2c3c8ff2
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 16386269177
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2f0370f130370fc00c00fc03c7032
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 1029469197
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300d003c40ff103ff003fcc0ff30ffcc03f3003c003f00ff0000c033f00ffc0c0fc
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff30cfcc0ff300fcf3033303ccc3f303f3803ce30f38c03203f343fcd30338cfce
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 1032669197
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf48ca059428000281a3280000a04000000328101540026670a5280002810000000060000045e9180000099c5e528528000281
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa04ce2ad5460133a462a8e000120c0004e2f48301540000e099460000a26000b17a5434aaa267163da32800259340554e2fa26
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99a6719c5f17a40048000), (unpackWindows 10 3 5 0x28ca15546518aa300553285a14a52940028000), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 1035869197
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab499e6ac2ead2679ab0d33499e6ac0055000999c0000000060000045e9180000099c5e534cd000999c
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65d53cd6fa40554f35be955d53cd6fa6eaba679555000a0001434002c5e950d2aae99e55574cba679555
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ead000964e015538bf498aad267163e569804cf5195a60000d2666993cd6fa40550000382d3340000e099a60000d26
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x669804cf3ac00281338ab569804cf3ad9a3800048355d404cf5999750133d662a8e000120c0004e2f483
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3628442097230) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1487752354793) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x99e4099a6719c5f17a40048000), (unpackWindows 13 3 5 0x699abab4556b4cbdd572aaecd315a632ea55d402a80028000), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3628442097230) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1487752354793) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 1045469197
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc303f0ccfc30ff03f30000c00c300ccc00ff0
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc320cf343fcd300c83c0d003c40ff10c0340ccd
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3330f38cfcecc0ccc0ce33cc8030e03c38ccce
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcc0ff30ffcc33f3cfccf30f3cf3cf33f3
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1048669197
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb37e22a4b1b80188b1000a000143400000032810000f48ca04002cde950d8dca0000a04a528000281b94a0000a0400026b3794000000006000004de918001540026a72f1b8000281
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x159bd20c00281359ab8dd804d713a3760000c26015559bf098aa380004838de204d6f863788000be1016359bef84b1ba6b363d2c6e9ae22c6f1ba6b88b1bc6e00259540550000382
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197482161) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6b3acdf37a40048000), (unpackWindows 10 3 5 0x2f1b96378de202c405546e5b94a52940028000), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197482161) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 1055069197
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff340ff10c03433cd033f00ffc000c00ff0303f000f1
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f3300fcc33f333f3b303330338ccce30f383333
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1064669197
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33433cd0c03400f103fc7300d3c0c4cffccc0c4c0fc000c00ff003ff3f031
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f3cc0cc33f303fccc0fe30ff8c0320ff373fcd300f8cffe
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1077469197
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3400f103fc4300d0ffc0c0fc000c033f003fc00ffc
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcccffecc0cc33f300ff8c3fe0ff34c032303f80ffe
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 1087069197
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf340ff10c0340ffc000c00ff0303f000f1
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcccffe300c8c0fe30ffb3033
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 1141468817
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3034ff1ffc43f103c70f1cfc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0feff373cd3f37ccdc334ccd0f37032
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 1151068817
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f37ccdc334ccd0f34c0d3fc7ff10fc403003c70f1cfc40cd
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0f333cc3f330cc3fecff80fe00fb03ec3f80f3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 1157469137
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403c00c00f0c3c00f1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0cec33b0323034ccdf33700e
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 8847068817
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003c0cef037032c338cf1f3c40f100c3030c3c4c0d
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 1173468817
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3200c38cc3203334c03230cc800f10c0343330000c00c300fcc03c0d
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0ccc3ce30338ccce33f3b3333
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 1176668817
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33033b0cef037cf13037032c3c7f3103c733100c03313cc4cf1
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 2463068817
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33430cd3c334300d0cfc43ff10f03400f130fc0cff0033c00030003c0c0f0333c003f1
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0ef0c38cf0ef303bc00e33038c30e033c8c33233cc8c0323cf34ffcd330c8c00e
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33cc0ccf033f3f3bc3ce33f3830330f338cccef333830ce3033bc0ce03338c3ce
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f00c3c330fccfcf30f3cf3cf3ff3cfcccf3330fccc33333f0cc0333cccccff33
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 15263068817
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f00ccc333333338c0ce0333b3033300c8300d0cf34fcf0000c0f0f0003c40cf2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 1189469137
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f10ff33fc3ff30f1
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ccd30340cdc337ccd
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1205468817
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc73f03fc3cf000c0cf00fc3ff0
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fec0f80fe0ff8fcdff343cd3337ccdcf37032
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1208668817
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf100c00f1c3c7cf1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032f034ccdf33703e
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 2498268897
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc0dc0c80330f300f100c000c03330f1
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cff3c3cc3f3cfcc00f
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 2498268937
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0323037c0d30cf0f133c400c00c303003c7cf1
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 8901468817
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f10c03700f1303c403f1cccc000f0000c300300ccc000f1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c030ec0c3b303333334c0320c3340ccdc3334c00e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 8904668817
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf300c8030ecc0cc300d000c03330003c40ccd
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 8911068817
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cfcc0cc00f300fcc0ccd300c800f1000c033300c034030e
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0x3300), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 8917468817
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3200c38cc3203334c03230cc800f10c0343330000c00c300fcc03c0d
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcfcffccc0cf3333f30f3cf3cf3333cc0cf3c33cfccf33f3
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 8920668817
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f1fccc433313ccc400f13f0c40c310f0c4f330000c03330fccc3fc31
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033fc30e00c38c30ecc0cffccd300c83ccdfc0340ccd3f337c032
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 8927068817
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3b303333cc8cc3230cc8030e03334300d0f0343f30000c03330003c4c032
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3033c0ff3cffcccccf00fcf30f3cf3cf3f33cf0cf3333003cf33f3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 8936668817
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33370ccdcc3c4300d3c03400f1c03c73330000c033303ccc030f1
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033f033e30cfb3033300cbc032f33343ccdcf334033e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 8949468817
noncomputable def c760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f00cfc00cf0000c033300c3c03cf0
noncomputable def c760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340ccd0f334300d003c403f103fc430cd
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c760tll c760tlr
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033ccffecc0ccc3fe333f803fe03ff8c0fe30cf800fe300f80fcd0ff34c03200cf80cfe
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c760t⟩
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tll.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlr.values = true := by
  decide +kernel
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 8959068817
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cfcc0cc0cf300fcc0ccd300c800f1000c033300c034033e
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 10178268817
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf30cc0cff037cf13037032c3c7f3103c733100c03313cc4cf1
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 11477468817
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3b30330ccc8cf320fcc83c0d300c800f1000c00c300c034cc32
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3cf3f3cffccfcf3cfcccf0f3ccfccfff3
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 11509468817
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cfc00ff00ffc03cf0000c030f0033c003f0
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f343ccd03fc4300d0c33403cd
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f8c0fe033f8cf3e0ccc8c03e03cf800fe
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cfcf33033f303330ff80ffe33ff8f0f3
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 21704668817
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4ff000c03f0cfc3ff0
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400d3034ff1c3c43f1cfc7ff1
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c765tll c765tlr
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fc3ce033b0cecf3800e00cb0323f37ccd0f373cdff3700e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 21707868817
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdffc73f13fc4c0dc3c7ff003c73f000c03f03fc03f1
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf3b0ce0f38c33c03b032003bfcdcf34fcd00c80ce
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 21720668817
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333130c7c310cc4ff000c03f0cfc3ff0
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1fcc40f1c3c7cf1
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccd3037c0d33343cd
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303fc3cec0380cec33b3ce
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 21727068817
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc0ff033cf303303ccc03f300f380fcd300c800f1000c033f00c0340fce
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 21736668817
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc70f10fc4ff1f0c7ff030c73f000c03f03fc00f1
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcffb0fe0ff8c33c0fbfcdc0cb3cdf3343cd3f340fe
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 21749468817
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc70f10fc4ff1ffc33f03fc3cf000c0cf00fc00f1
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcffb0fe0ff8c33c0fbfcdc0cb3cdf3343cd3f340fe
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 21752668817
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dffc4c0dcfc7cf10fc4ff1c3c7ff003c73f000c03f03fc0cf1
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcffb0fe0ff8c33c0fbfcdc0cb3cdf3343cd3f340fe
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 21759068817
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3303fc03fe03ffb30330c0340fcd000c033f0003c4c032
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 22981468817
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc0c8ccdf33700effc73f13fc70f100c00f10fc4c0d
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 23013468817
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0f8c3303ff032c334ccdf33403e
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 69788897
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 133788897
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c400c00c0cf0f3c0031
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cec33bfcd0f373cd3f37032
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 197788897
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cf000330f000c00f033c00f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338003c0cb00e0338fcdff343cd3337ccdcf34032
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 261788897
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 389788897
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 453788897
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c400c00c0cf0f3c0031
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c80cec338fcd30343cdcf37fcd
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 517788897
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cf000330f000c00f033c00f1
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338003c0cb00e0338fcdff343cd3337ccdcf34032
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 581788897
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 709788897
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380330f3703200380f13034cf000c0c3000300cd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 773788897
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c400c00c0cf0f3c0c31
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0cec33bfcd0f373cd3f37032
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 901788897
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370f1303400c00c0cf0f3c00f1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc0ce3f37fcdc0cb0ce
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 1029788897
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cf000330f000c00f033c00f1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce00cf032c0380cecf34fcd3337ccd0f37fcd
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 1093788897
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3703203380f100c0cf00030c0d
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 1157788897
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000c30fc3c3f00003003f0000c030f0cc3c303f0
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3433cdccf34c3cd0c03403cdc0f37c3cd
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0cef033800ce300c800f2c03cb00ce
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 1221788897
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3003380033003cc300d00f34000c000c030f0003c4c032
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 261788997
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 389788997
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
