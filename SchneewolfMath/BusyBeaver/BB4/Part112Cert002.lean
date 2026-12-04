import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c289M : Machine 4 := unpackMachine4 17166697217
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c83fdc3f4cfdcff4fc10f073c1030403030c3c30c3040fd
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff00300fc0ff3f383cecf3b0ce30380ce3338003
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 526705237
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c30c033ccc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2003b3f200cb0320fc8ff2
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 526705257
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffc800ef3c83f200cb03233cb3f2
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 526705277
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7ccc00c0c3033300c1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ec038ff2c0c83f2cfcbff2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 526705337
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ccc3f300c133c0ff000c0c303cc030c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c00e00c83320fc830e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1807361217
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce000c3c100c00f00304032
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3087361217
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 14607377217
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 14607385217
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00cd
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 14607393217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00cd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 14607409217
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3400cd00f340cc10ffc000c100f043cf00c3c00cf003cc000300c0c00330003c033f0
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f000fc033f00f0c00c30330c0fc3033380f0e00338000e00cc80f3200c380003
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 14607425217
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c10033433f00ffc000c10c3c00cf0000c03030003c03cf0
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f03cc8000e03f34003200cc800ce
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 14607433217
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd003340ccd0030433f00ffc003c10c3c03f30003c03c30000c030300ccc03cf0
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f000fc030303c0c0c3f0000c00ce03338000e000c80c32030380c03
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 14607457217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c10f04c3d33c3cf000c0c3003c3c01
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0338003fff4032f3f43fd3ff7032
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 14607473217
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0ce00c800e000ccfd0f040fd03c003030c3c300307cfd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 14607497217
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00fd
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 14607513217
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff400c100f0400fd033c033f0000c03030003c03ff0
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00f0c0fc3000fc0cce03cc8000e003380003
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 15887377217
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0ce000f0320f34032003800d03043c1000403003c0cf030040cd
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 15887385217
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00cb03203380c10f04cf000c00f030043cd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 15887409217
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c03cf00c3c00cf0c33c000f0c03c30f30000c00f3033cc0c0f0
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c100f3403c1c0f04c3c1c3304ccc10030700c1033043cc1
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c308tll c308tlr
noncomputable def c308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0e00338000e03c3b0f0e03ccb0f32000cb0032300c8cf32
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fc3cff03c3000ff003f333380003303380ccec333803c3
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trl.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 15887417217
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c04c0100070010c043f0cfc30f000c00f033c0ff0
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd303430dcc34fc100343c1c304cc1cf0700d
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e0c3b3f2c3c83f20038332ccc8032cf34fcdc0c80f2
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0c03f0cfc0030c0c3ce033b0cecf380c3
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 15887425217
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0033c30cf0333c0c0f0000c000f0c03c030f0
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3433c100f3703c10030700c100f04c3c1
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338000e0033b0f32c00c8c03203cc8cf32
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff003f03cfc00030333b0cce33338003f
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 15887433217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x45362dd4d22a676eb1648a98000c210001678c80400022ad201011403b75348a99db16e022a716c5b800000115690000000006000006acf18022a6001db800000003201
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4537569bf0114002275c0021dbab2b54f0d8b63a80450000403000916eacac0020008aaa000804554d80026acf50e54f00000e08002000050e0000dd59e4953c00ed8ea
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 595328740441) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8b7476e9bab01158b6276c7567b62d01da00200038000), (unpackWindows 4 3 5 0x22a602280020000), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 595328740441) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 15887457217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c10f07c3df3c0c0100c00f033c3c01
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce000c0320ff4ffdfff7032
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 15887465217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c133c0c0100c00f0c3c00c1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccce000c03f00380cecff4032c0cb0ce
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 15887497217
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd30040c100c00f033c03c1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff000c03f03fc0ce00cb03200383ce
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 15887505217
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd0fc0c0100c00f033c00c1
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00300fc0ff00380ce00cb0320fc83ce
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 15887513217
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x10a0073e16510a6473e179c5e5230000134d7943400005c74429900001e217948c00004d7400000000c40100001c443100400000086cf100000000000c00000085c4430010a6400073de0000021b3c401
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x10a0002196f65e5000138e3d97940001cd3f0001073e170ad97940005e33700428f85c651c00040086ca3e2997801cf521800003e1711120001000002838000485c44a0e0001000086ca8010a00000803
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182922657138434) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x1cf84f85c0086e17110073c00080001c0000), (unpackWindows 6 3 6 0x29978429965e50010a000100000), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182922657138434) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 17167361237
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f0400c00c00f00330032
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 17167361277
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3200380ce03043c100c00f00330032
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 17167361297
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3200380ce03043c100c00f00330032
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 17167361337
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c8033203cc800320330403c10c0c80fcc0033003cc003c0003000cc00f30033c000c1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f000fc033f00f0c00c30330c0fc3033380f0e00338000e0cfc83ff200c380003
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 17167361357
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320030403c103f0400cc000c000f000fc00301
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0000cc003000fc00ce003c8000e0c03803ce
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 17167361377
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303200cc800c100f0400320033003cc000c000f0033c00fcc
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f0ffc8000e0c3c83cf20cfc800ce
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 17167361397
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f20ccc83f32030c800320c0c83c320030403cc03f3000cc000c000f00333003c1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f000fc030303c0c0c3f0000c00ce03338000e0cfc83ff2030380c03
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 17167361477
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300300fc0ce0038c0e000c3c100c80fc00c00f00304c32
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 17167361497
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0cef0c800e000c03203043c133f003003c00fcf3f0c32
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 17167361537
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc803c103f0400fc000c000f000fc000c1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc003000fc03ce00038300e003380003
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 17167361557
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3200380ce03043c100c00f003f0032
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 17167361577
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04cffc0030403c1003f0c0fc000c000f003fc00ffc
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe03fc83ff2cffc833f20c0cb303200fcb33f2
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3b33ce03f383fcecc33803cecc03800ce0c33833ce
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc00ff3000c003f300fcc0ff
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 17167361597
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc803c1000c83032003f00ffc000c000f0033c000c1
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00f0c0fc3000fc0cce0ffc8000e003380003
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 18447361217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000cc030f0403200c00f0030400e
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 719369457
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f0c010304cf000c303030c003c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0c800ec0383cd30340cdc3373cd
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 1999377217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 3279377217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 4559377217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 5839377217
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 8399377217
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 9679377217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 10959377217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 12239377217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 14799377217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 16079377217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c010304cf000c0c3003c0001
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce00cf03203343cd00c800e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 18639377217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103c30f000c0c30f0c0001
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0cec3380333334032c0340cdc33400e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 21199377217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 22479377217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 23759377217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03043c100343f000c0c3003c0001
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03c83f200383ce
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 3279393217
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040cd
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 4559393217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00cd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 9679393217
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040cd
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 10959393217
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00cd
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 16079393217
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c13034c0100c0c3033c00c1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03300fc00e0f373cdc0c8033
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 16079713217
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340c100c0c3030070c1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03300ff3ce33c800e0f38033
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 21196833217
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c0c3003c00cd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 23759393217
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c83c103343f000c0c3003043f2
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 23759553217
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040cd00c0c3003040f2
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 716849237
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c10c307033030cc03030000c0c03000cc0300c
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f330c380033c00ccc00e00c3b00cd0f30400cd0003b030e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 717009257
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c3304c0010030700c1c0cc0c330000c0303000cc0300c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf030e30c380033c0008000e0f30400cdc0334030e
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 717169257
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc13000400c1c0304c3300c0300330000c03030c0cc00001
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c38c30e000cf00020003b00cd0f30400cd00008030e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 717329257
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3304ccc10030700c103304c3300c0300330000c03030c0cc0c001
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf030e30c380033c0008000e0033700cd00008030e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 717489257
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c3304c0010030700c1c0cc0c330000c0303000cc0300c
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf030e30c380033c0008000e0f30400cdc0334030e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 717809257
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330700c13000400c10c307033030cc03030000c0c03000cc0300c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03cc0033c0c38c30ec00cc000e3003b00cd0f30400cdc0008030e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 717969257
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc000e00337000200c38c001003040330000c030300c0300cc1
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 718129257
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300c3800330c00b000230008000e03304c001003040330000c030300c03000cd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 718289257
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030c3300ccc00330000c03030cc0c30330
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3070cc133304c0c13000400c1c03040cc1
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c363tll c363tlr
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cf00f3033ccc03330c380033003cc030e0003b000ec333700cd303340ccdc000b030e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 718609257
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c3304c0010030700c1c0cc0c330000c0303000cc0300c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf030e30c380033c00c8000e0f30400cdc0334030e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 718769257
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330400c10c0073001c0304c3300c0300330000c03030c0cc0c001
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03ccc30e00c3b030e000cf0032300c800cd0f3073cc1c0334000e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 718929257
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccc10f3040cc10030700c1c3304c3300c0300330000c03030c0cc0c001
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c38c30e000cff032000383032c033700323c0c8030e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0ccc00), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 719089257
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33070cc100307030c3000700c10c033033030cc0f030000c0303000cc0030c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03cc0033c0c38c30e0c0cf00320003b00cd0f30400cd0c334030e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 719569257
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c130304c3300c0300330000c03030c0cc0c001
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c38c30e000cc000ec003b00cd0f30400cdc00c8030e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 719889257
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f3000cc00f30003800cdc00c8030e00307300c300040330000c030300c0300cc1
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 717009277
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c130307033030cc03030000c3003000cc0300c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c38c30e000cc000ec003b00cd0f30400cd30008030e
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 717169277
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc1c000400c1c0304c3300c0300330000c03030c0cc00001
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c38c30e000ccc0020003b00cd0f30400cd00008030e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 717329277
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333043cc1c03040cc1c3304c3300c0300330000c03030c0cc000c1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf030e30c38003330008000ec03340002c0008030e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 717489277
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc13330400c1c03040cc1c0cc0c330000c0303000cc0300c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03ccc30e000cf003300038030e0033700cd3000b030e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 717809277
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00f330008000e00c3800c1033040330000c030300c03000cd
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 717969277
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc000e00334c00200c383001003040330000c030300c0300cc1
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 718129277
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc000e30008300200c3800c1033040330000c030300c03000cd
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 718289277
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f00c0300f30c3cc0cf3000cc30330000c030303c0c0c330
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0334ccc10f30400cdc03040cc1c0c3030cc003070cc1
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c38030ec0c38c30e00308000e00f3703cd30008c00e
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcc00f3c03cc03f30c0cc033333c380033c00cf0333
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xccc00), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 718609277
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc1cc030330cccc303330cccc33030000c0303000cc0300c
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033cc000e00c380033300c8c0f2303340ccd33334ccf2
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 718769277
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc000e00334c03200c3b3001003040330000c030300c0300cc1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 718929277
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300c380033fc0cb30323c0c8000e0033400c1033040330000c030300c030c032
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 719409277
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f003cc30f3033cc30330000c0303000cc0c330
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334ccc10f3040cc10c33000c1c03070cc1
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38030ec0c38000e00f3703cd300c8c00e
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf00f300fcf0033c3c38cf0e000cc00f3
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xccc00), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 719569277
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3304ccc1c030430c103304c3300c0300330000c03030c0cc000c1
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f330c380033c00ccc00e00c38c0320033700cd0003b030e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 719889277
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdfc03000c103304300c000c0303000cc0f00c
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cc0033f00c8000e00c3800f3
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 716849297
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc1cc030330cccc303330cccc33030000c0303000cc0300c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f300038030e303340ccd333340033
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 716849337
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3000c303030c3cc0cf000c0c300cc0ff0
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f3400e3f300c1033430e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 716849357
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30ccc3cc0cf000c0c300cc0ff0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f3400e003430d033430e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 716849377
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc0c0c3c30f3000c0c300cc0cf0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc00e03040cd0f3430e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 716849437
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f0f3cfcf3c3cffc0c3c0cf3cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f30c3bfcd00380330f34ccdf3340c13ff3ffc0334fcd
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 717009457
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330700c13c00400c1f03070330f0cc03030000c3003000cc0303c
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c3bc30e000cc000ec003b00cd3f30400cdf0008030e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 717169457
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330400c1c0004f001c0307c3300c0f00330000c03030c0cc00001
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c3bc30e000cfc0020003b00cd3f30400cd00008030e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 717329457
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3307ccc10030700c103307c3300c0f00330000c03030c0cc0f001
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c3bc30e000cfc0020003800020033700cdc0008030e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 717489457
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3307ccc10030700c103307c3300c0f00330000c03030c0cc0f001
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cfc30e000cf003300038030e0033700cdf000b030e
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 717809457
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cc10c3040cc100307033c3c00700c10c0f3033030cc0f030000c0303000cc0033c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3000cf030e30c3b00333003bc0020003b00cd0f30400cd0c334030e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0ccc00), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 717969457
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc000e00337c00200c38f001003040330000c030300c0f00cc1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 718129457
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3033c0ccc0f3300c0f3033030cc33030000c0303000cc3c330
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc13f3070cc133307ccc10c304f0c13c00400c1c03040cc1
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ef003bc0023c008000e033370ccdc0334c0cdf03343ccd
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c33ccc033003cf00f3f0c38003300c3b030e30c3b0033
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3c3f0cc00), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 718289457
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc1033070cc1c0304f00100304f0c10c0f30330f0cc3f030000c0303000cc0333c
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3c00cfc30e000ccf03300c38000ef0038f0cd0033700cdf000b030e
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 718609457
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c00cf3c3300ccc0f33000cc30330000c03030cc0c0c330
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33040cc1c3304ccc1c030430c10ccf0f00100304f0c1
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xe3003b0ccd0f337c03230337c0cd3f30400cdc03340ccd
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc00f3c03cc0cf3f0c38003300c3b030e30c3b0033
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3c3f0cc00), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 718769457
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300c380033f00c800cd300c8000e0030730013c0040330000c030300c0f00cc1
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 718929457
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc030e000cff032cc0c8f0320003800cd003040cc10c0f000300c0c003303c007c032
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 719089457
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf3c3300c0f0033c00cc30330000c030303c0c0c330
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc1cc3040cc1c330700c1f0cf0f0010030430c1
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe0c33730cdf00c800cd0f3073cc13f30700cd
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c00cf3033003cfc30e00c3b030e30c380033
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 719569457
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc1f3304f0c10030700c103307c3300c0f00330000c03030c0cc0f001
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3f0c380033c00cfc00e00c3bc0320033700cd0003b030e
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 719889457
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304f001fc004303c000c0303000cc3f03c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc00f33c3cc030e00337c032000380033
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 717009477
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc1f3304f0c10030700c1033070330f0cc03030000c3c03000cc0303c
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3f0c380033c00cfc00e00c38f0020033700cd0003b030e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 717169477
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc1f330700c1f000400c103307c3300c0f00330000c03030c0cc00001
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c3bc30e000ccf0020003800020033700cdc0008030e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 717329477
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3304fcc1c03040cc1c3307c3300c0f00330000c03030c0cc000c1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3c0c3bc30e000ccf0020003b0002c03340002f0008030e
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 717809477
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00f33c008000e00c3800c1033040330000c030300c0f000cd
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 717969477
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc030e000ccf00200334300200038000d003040cc1000f000300c0c003300c0f0300d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
