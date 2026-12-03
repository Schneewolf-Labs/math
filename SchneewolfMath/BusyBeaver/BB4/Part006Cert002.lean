import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def c239M : Machine 4 := unpackMachine4 18963841567
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f033c3cf00c000003000f03f3c
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce3f380ce333bcce0c080c2000430100083c2
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccf33fccfc3300ccc330ccc0f3
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 18967041567
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8030103c0430fc0000000c0003f00001
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc303300f0803ce000ccf033
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 18970241567
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040023ff3ffc0004cfcf3f03c000000c003f03fc
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38f0efc383ce303bc0e03083c2003830e
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 18973441567
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43fc3ff3ffc03f0cfc00000c00f03cfc
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffce00ccc330f083ce00083020308fce
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03f33cfcf33ccff3303cc3f3
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 18995841567
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3083c20c07ffc00040020ff0cfcf3f03c000000c003f0ffc
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3300fc0333ffbffe30cfc3f
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 18999041567
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8030103f0430fc0000000c0003f00001
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc303300f0803fe000ccf033
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 19005441567
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff80c20c040020f08cfcf3f03c000000c003f0001
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30ffc3300ccc330fcfc3f
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 18944641587
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf080330c040020308cfcf3f03c000000c003f0001
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc3f300fc0ff
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 22787841207
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200380330c040c100000c00004002
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22791041207
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200380330c040c100000c00004002
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 22819849207
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 22819857207
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 22819865207
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 22819873207
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 22819889207
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22819897207
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 22819905207
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 22819913207
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 22819929207
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 22819937207
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c07301c3000010000c000303001
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c200f8033000b002c30403dc0f40c2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 22819945207
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330403d03073013c070c1c004cc000040c00000c00c300301
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc03300fb03ec0cc0c2c3080020cf733d3008cc2
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 22819969207
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 22819977207
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 22819985207
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22823041207
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013004301cc0400100000c0c303001
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e00cc0c2c304002c00b0c2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 22826289207
noncomputable def c264tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d4dc651928dd3719464a374da651928001c99464a1d4da651928001d19464a00075991928753766464a374d800991800000000401d4d8009918000800264a374dd991928
noncomputable def c264tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d4d8019a29dd3600668a40000132711dd3719599400000002201001c00668a774da656650001d195994000726566507537665994374dd99665075369959941d4dc656650
noncomputable def c264tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1972987472) c264tlll c264tllr
noncomputable def c264tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a3273903a8cb32db40004acc739dd3719668a400032cc7390000c8c9ce774da659a29001d19668a40072659a29753766668a774dd999a29753699668a5d4dc659a29
noncomputable def c264tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x75996532753766594cb74d8000302a6e928cadb5d4d8000302000800014280ea3232b6da6e8c8cadb40ea0132b6d03a92b32db69ba4accb6da6e804cadb40ea4a32b6d
noncomputable def c264tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867480808301) c264tlrl c264tlrr
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973000745) c264tll c264tlr
noncomputable def c264trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x374dd99154a001c9945528007599154a7536002552b74d800954a75376645529d4dc656532dd3719594cb74da656532001c99594c9d4da656532001d19594c8007000954a
noncomputable def c264trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29ba0132de603a8c8cb79a9ba4accde6a6e8cb337980ea4accde603a804cb7980ea0000de6a6e80003799d4dc65154add369945528007465154add3719455280ea32ccde6
noncomputable def c264trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013708752202) c264trll c264trlr
noncomputable def c264trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29b50132cc70394c8cb31e9b54acccc7a6d4cb3331c0e54acccc7039404cb31c0e50000ca7a6d4000329e9b3000048303a928cb79a9ba4a32de60114000120c0e532cccc7
noncomputable def c264trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39528ca36e9b54a328dba6d404ca36c0e532328dba6d4c8ca36c0e54acc8dba6d52b3236c0e532cc8db039528cb31e9b54a32cc7a6d4cb3236c0e501328db
noncomputable def c264trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2866138000583) c264trrl c264trrr
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867480178150) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3800468907314) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46564cad665a519323202651945328d9919598cb300048000), (unpackWindows 7 3 5 0x1ba6dd4dd37403a800380020000), c264t⟩
theorem c264tlll_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlll.values = true := by
  decide +kernel
theorem c264tllr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tllr.values = true := by
  decide +kernel
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1972987472) c264tlll c264tllr (by decide +kernel) c264tlll_closed c264tllr_closed
theorem c264tlrl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlrl.values = true := by
  decide +kernel
theorem c264tlrr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlrr.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867480808301) c264tlrl c264tlrr (by decide +kernel) c264tlrl_closed c264tlrr_closed
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973000745) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trll_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trll.values = true := by
  decide +kernel
theorem c264trlr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trlr.values = true := by
  decide +kernel
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013708752202) c264trll c264trlr (by decide +kernel) c264trll_closed c264trlr_closed
theorem c264trrl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trrl.values = true := by
  decide +kernel
theorem c264trrr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trrr.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2866138000583) c264trrl c264trrr (by decide +kernel) c264trrl_closed c264trrr_closed
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867480178150) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3800468907314) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 22826313207
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x218fa5adb50263ed6b6d4098f812db50863e04b6d4098fa5adb50863e0026c600020009b28000000004000005b53710263e0026c600005b53740
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4c35b6d7d0430d6db5f410c0136d7d013096db5f410c25b6d7d002000770a40025b5dc29000000088040006a6e201000004da04404c0136d7d
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2306319506256) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31f300004830114000120c10c0000ff601309b6bfd804c36daff6263e04da9a898fa5b6a6a000800014280025b5353a0020002556898fb5b6a6a
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x20db6a78c00226da9e300209b6a78c00236da9e3c7e804b5b6f1fa25ad6db01149b6bb3c04536daecfc7e80025b6f1fa35ad6db
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061657767) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2306263220994) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdb6936d35b64b6c04dada9b5ad4b5a04b40048000), (unpackWindows 7 3 5 0x10c7c98f8218013000400020000), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2306319506256) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061657767) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2306263220994) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 22826369207
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010f3033cc00000730c00000000c00c3000cc0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8033d30cf43cc10c30730c1033073cc1
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf83cc2cf30b30c2cc00800c20c3080cc2
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cfcc03300cf8c33e000cc003f
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22829441227
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc03e00080c200cc0010c0400c00000c003300c1
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 22829441267
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f030803e00cc30103040cc00000c00004002
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 22829441287
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f030803e00cc30103040cc00000c00004002
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22829441347
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f030803e00cc30103040cc00000c00004002
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 22829441387
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2033080cc100c0400c10000803cc03f300cc00000000c0003300001
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc3ff30f3cc33f3000fc033303ccc003300cf80f3e0c0cc30f3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 22829441467
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c04cfc00000c003f3cfc
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33f0cfc3e030803e30f8033
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 2403969207
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 3683969207
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 4963969207
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 6243969207
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 8803969207
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 10083969207
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 11363969207
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 12643969207
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f830103040c00000c00000403d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 15203969207
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 16483969207
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30700c130c040301c0c043301c0004c0c00000400c0000003000c03003001
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00fc0033000fb003ec00cc00c2c03080002000f7003d30008c0c2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 17763969207
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30330c00330000c0000003000cc00030c0
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4003d300f430c10000403010030730c1
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30b30c20330800c2000083002cc00830c2
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cfcc033000f8c03e000cc003f
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 21603969207
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 22883969207
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 24163969207
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 16483985207
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f70010000c000004c01
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc03300fccc2c0080c2c30803e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 17763985207
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8cc100f703dc0040c10000c0000070c1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00cf03300fc03e030b0c2330b03e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21603985207
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1123993227
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c0003000300300c
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f07001cf30fcc0004c01
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec00803e03fb3fd00f703d0ff4002
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f3cff803303cccf3
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1123993247
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fd00f703dcf070c10f04fc1c004fcc0004c0c0000c0033300c1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f3cffb0fe0ff803ecff400203f8033
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1123993267
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd00f703dcf070c10f04fc1c004fcc0004c0c0000c0033300c1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cc03303cccf30ff80fec3f803e000b002c0fb3fe
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1123993327
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc03e00f400203f8001030400c0000c0030303c1
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1123993447
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f04f3c100f0700c1f030703c13c0040001c0004303c000003000cc0f000c1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3f03cf0033f03f80033003cf003e003fbc002c00f40002000fb00fe
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 21613473207
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f030803e00cc0c1033400100000c00c04002
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 2413489207
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0040001c0007030000000c00000c00c300
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f04c0c100f0400c1c3004cc010f00700c1
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfb030230c08c0020033700cd000080302
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c00f3c03cf0033003fb00fe000cc3033
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 3693489207
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c1c004c010c073003c00c0000030000c00001
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd00080cdc3343cdc03430d0f073c1003730d
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330ff803330cc03e0cf80c20c0b3020f080fe
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf003cc0f33cc3f33fcc30f
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 4973489207
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1c004c0103073003c00c0000030000c00001
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2c008302cc083cdcf340cd003700dc334002
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc3330ffb3fe00cf33e03fb03ecf0803e0cfb0fe
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333c00f303c3f303cccf33fcc30f
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 6253489207
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c1c304c010304cc100073003c00c0000030000c03001
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e0cfb302c00830200f83cdcf340cd003700dc334002
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f303cf3333ccf0f330cc033c0cc3fe03fb0fecff8333
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 16493489207
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300700013c007c300000000300c0c000001
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0403c1c0f0700c1f3004fc0100307c0c1
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199681) c300tll c300tlr
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc00f3c03cf0033c03f800330c0cf003ef0c08003e00c0b00cd0000bc002c0c0800fe
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199681) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 2413497207
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33003c0c200f803303040cd00000010c04002
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 8813497207
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33003c0c200f803303040cd00000010c04002
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 15213497207
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc03e00080c200cc0c100340010000c000c040cd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21613497207
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f030803e00cc0c1033400100000c00c04002
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 2413505207
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0f073c13f04c0103040010003000c0070c1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f00ccc3303cc03e03fb302c0083023c0b0fe
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 15213505207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f30cc0f303f830200f803303343c130340010003c000304002
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 1133513207
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e00f340fcd000080cc10000000010030400cd
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f30cfcc033303cf800330c0cc0f33
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3693569207
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd030403d03f400100000c00f00301
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03303083c200f8c33
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 4973569207
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0103043010007001cc043c0cf030c000000c03300fc0
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3302030b002cff40020c080fdc3f433d0f073c1ccf43fd
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330ccf3fec3f83fe00cc33eccf803e0f0b3c2c0f80fe
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333c00f303c3f303cccf33fcc30f
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 6253569207
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc3c200f8c3300080c103f400100003c00c040c2
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 21613569207
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0330f0803e30cc00203040fd000400003003c00c040c2
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 2413577207
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c004c01000300000040c1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f803330cc03ec3f4002c0080fe
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 15213577207
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fc0fe000803e00cc3c130f40010003c0003040fd
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 21613585207
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0330f0803e30cc00203040fd000400003003c00c040c2
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 2419841207
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f80330c040c100000c00004002
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 3699841207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f80330c040c100000c00004002
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 15219849207
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 15219857207
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 15219865207
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 15219873207
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 15219889207
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 15219897207
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 15219905207
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 15219913207
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000400d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 15219929207
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 15219937207
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c07301c3000010000c000303001
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c200f8033000b002c30403dc0f40c2
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 15219945207
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330403d03073013c070c1c004cc000040c00000c00c300301
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc03300fb03ec0cc0c2c3080020cf733d3008cc2
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 15219953207
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c100f4c3d03000010000c00f000301
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3f00f8033f3f40020308c33
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 15219969207
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 15219977207
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 15219985207
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 16499841207
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013004301cc0400100000c0c303001
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e00cc0c2c304002c00b0c2
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 17779849207
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cc03e30080c2c0f830d0304cc100040000300cc00c04002
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 17779857207
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cc03e30080c2c0f830d0304cc100040000300cc00c04002
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 17779865207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cc03e30080c2c0f830d0304cc100040000300cc00c04002
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 17779889207
noncomputable def c336tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eab8019650001d9665942eabea5a92800080065941cab8019650baaf966a4a00076a5a92800000000400007659a92872af966a4a1cabea5a928
noncomputable def c336tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76591a2972af96468a5cab8009a19baae00268640020009a29baafa9659400000002201baaf96659400076a5965072afa965940000032c711
noncomputable def c336tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970288563792) c336tlll c336tllr
noncomputable def c336tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe5332cd5d55d4ccb35740004b5273903940cb3575575032cd5d0000ccb1ce40004b2c739001da9468a5cabea51a29baafa9468a40003352739
noncomputable def c336tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x157a0000ca6001c00654caeab80003020008000142804a0000ca603952d4b5755754b52d5d55d52cb35740e53352d5d55d4cd4b575cab8000302
noncomputable def c336tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61550546269) c336tlrl c336tlrr
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207239113257) c336tll c336tlr
noncomputable def c336trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xea332ccc655e8ccb331aeabea5953203a80cb331957a032ccc6baaf96654c80076a59532baae00654c8007659953272af96654c9cabea59532
noncomputable def c336trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cabea5a54abaafa969529cabe59a54abaaf96695280076a5a54a03a92d4b31957a4b52cc655e92cb33180ea3352cc655e8cd4b318007659a54a
noncomputable def c336trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62892723398) c336trll c336trlr
noncomputable def c336trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe53352be755d4cd4af9d575332cbe703952cb2f9d5754b2cbe703940cb2f9d575032cbe70114000120c0e50000be755d40002f9c0e5332cbe7
noncomputable def c336trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe54b528eb55d52d4a3ad5754b2c8eb0394cd4a3ad57533528eb0394ccb23ad575332c8eb55d52d4af9c0e5032c8eb55d40cb23ac0e54b2c8eb
noncomputable def c336trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61550701543) c336trrl c336trrr
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1473979090051) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970182133042) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a96b2cd6a59cb3200665a933529658ccb01960000), (unpackWindows 7 3 5 0x1755dcab800e55d407280020000), c336t⟩
theorem c336tlll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlll.values = true := by
  decide +kernel
theorem c336tllr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tllr.values = true := by
  decide +kernel
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970288563792) c336tlll c336tllr (by decide +kernel) c336tlll_closed c336tllr_closed
theorem c336tlrl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlrl.values = true := by
  decide +kernel
theorem c336tlrr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlrr.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61550546269) c336tlrl c336tlrr (by decide +kernel) c336tlrl_closed c336tlrr_closed
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207239113257) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trll.values = true := by
  decide +kernel
theorem c336trlr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trlr.values = true := by
  decide +kernel
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62892723398) c336trll c336trlr (by decide +kernel) c336trll_closed c336trlr_closed
theorem c336trrl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trrl.values = true := by
  decide +kernel
theorem c336trrr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trrr.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61550701543) c336trrl c336trrr (by decide +kernel) c336trrl_closed c336trrr_closed
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1473979090051) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970182133042) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 17779905207
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3073cc0000040301cc3000cc00000000c00c3003cc0
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300230c3400020c00b3cc1cc3040cc10f304030d
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f83cc2cf308003e0c30b30c20f00b3c02003080cc2
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f000fcc03f00cfc033330cf80033300ccc333
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 17779913207
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22010001cdb88060ac837b75022b3bdedd420acef7b75022b2006dd420ac801b750000000004000003b9b7400008006dd408ac837b750
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45036ee6504140dbb9960ac836da4922b3bdb69260acef6da49000800268a40003b978410000ee5e0448ac8009a1982b200268648ac836da49
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3598353) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23b9b53a0021b77377959a037bdb65669bdef6d8008001b53a0128000369959a0000da60415bdbb9960ac80003020008000142959a001bdb6
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x115b7733bd599037b6bb5665bdedaec1050000cef0009b772eac0086ddcbab22b3bdba5c959300004830114000120d599001b6bb
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596064528754) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18638892645) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdbb8ee6f7bd837b0037bdb81b70000), (unpackWindows 7 3 5 0x105648ac8010041402280020000), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3598353) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596064528754) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18638892645) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 17779929207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cc03e30080c2c0f833d0304cc100040000300cc00c04002
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 17779937207
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cc03e30080c2c0f833d0304cc100040000300cc00c04002
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 17779945207
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cc04f010304001c0070c000000c03300301
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc0f8033c0cf0c23308c02ccf4002030803e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 17779969207
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x200cf4c33d0c30403010030730c1cf3000cc00f30030c00000000c0cc3000001
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033f300ccc03e000cc003fcf3080cc20f30830c2cc00800c2cc308003e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 17779977207
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010f3033cc00000730c00000000c00c3000cc0
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8033d30cf43cc10c30730c1033073cc1
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf83cc2cf30b30c2cc00800c20c3080cc2
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cfcc03300cf8c33e000cc003f
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 17779985207
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b300230cf730c100cf4000200304000100c0430c00000000c0cc30030c1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f000ccc033300ff3cc2000f80cc20c30b30c20f308c03e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 15226369207
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15255153207
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c203380330c0403d0000c000004002
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 15261553207
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3080cc200cf40f3d000083fc00000430c00000030000cf00003d
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0cfcc3ff3000fc033303ccc003300f380fce0c0cc30f3
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 15232769207
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc002030803300043010000c00030003d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 15271177207
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c133070010000c000004c01
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03e00cf0c2000b002030803e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 15274377207
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8cc100f703dc0040c10000c0000070c1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00cf03300fc03e030b0c2330b03e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 15277577207
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43c100f40010000c00f0000c1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3300fc0fe00080c200f8033
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 15283977207
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c200f830103040c00000c00000403d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 15232793227
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c23000800c2c00f73001000f40002c0007300c00004300000000c0000c0303001
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff003ff00ff000ff00f3303cf003fc00cf33c2000ccc3c200f0b03c20cf0800f3
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 15232793247
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2c03080002000f7003dc00080001c0004300c000003000cc030c001
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff303cc003f003fc0033003cc33c2c0f08c3c2ccf0b00f3
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 15232793267
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030803c20030800023000b00c2000f40001c0004300c000003000cc033003d
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003f303cc003f003ff0033003cf33c230f0833c2000cf00f3
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 15232793427
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff00cc0c20f080f330f400100f7c000000c0030f0002
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15232793447
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc030bc0c2f000b003d0000800c23c0040001c0004303c000003000cc0f0003d
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ff003ff03cc003f003ff0033003ccf3c2c0f0bc3c2000cf00f3
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 19075841527
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20338033000430100000c000f0002
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 19079169207
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c203380330c0403d00000c00004002
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 19091841227
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x308030100008030200c300001000000300003000c01
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc30330033830ce000ccf033
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 19091841247
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf08000200c0800c2000040c0100000030000c3000c1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc30330033830ce000ccf033
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 19091841267
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c200008030200308000100000030000c300c01
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fcf0330c33800330c0cc00f3
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 19091841287
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c200008030200308000100000030000c300c01
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fcf0330c33800330c0cc00f3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 19091841327
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8f0cfc300013033c0c0000300003030c
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfceff38033333bcce03083c203383ce
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f33fcfff303cccf30cccf33fccfcf3
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 19091841347
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c200008030200308000100000030000c300c01
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fcf0330c33800330c0cc00f3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 19091841367
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20c08f0cfc300013033c0c0000300003030c
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfcce0f38fcef0380ce0f0800e3038cce
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part006
