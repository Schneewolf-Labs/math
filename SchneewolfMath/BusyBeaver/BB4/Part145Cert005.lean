import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c243M : Machine 4 := unpackMachine4 14656476477
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa37c98ac0003e4c897015401be46c00056e84030000842100c0005d0840300012add00c0003e55bc50000000ca04aa30003795002237caac00000000180518a0000600002800050c2a8c0000a040550000302
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4ab77caa37c8037d6e8ba1084200018000), (unpackWindows 4 3 5 0x15455180028000), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 15936476477
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e36caea400000032812a0c000da540fb806dac8000000006010628000180000a0001030a830000281
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdac739c0028db25230000dab72fc000364a797003236d63140078db56dd01500000c08054006d91b
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3369818293) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdb51b6401b40018000), (unpackWindows 5 3 5 0xf015054180028000), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3369818293) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 23616476477
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000c08aa30003795000cf932b14aa30000281000000006014628000180000a00014300000003281
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa37c98ac055006f91b0001265646c00032b24030000842100c00049084030001592100c0003e4c897
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77140738) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24cab2b21be401bdf265648921084200018000), (unpackWindows 4 3 5 0x15455180028000), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77140738) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 707676477
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf00ec3f70020fcf0f100c40f1333003030c0c0cf3300fd
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 710876477
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf00ec3f70020fcf0f100c40f1333003030c0c0cf3300fd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 714076477
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf00ec3f4002c0083f3
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 717276477
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c3f7002c0383f3
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 730076477
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfc02c3f7002300b00e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 739676477
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03ec3f70020fcf0f100c40f1333003030c0c0cf3300fd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 746076477
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03ec3f700230083f3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 758876477
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33003103c7c0c00c0c303030ccc
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf002f3c40fdc3f703e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 762076477
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f403103c70f1f030ccc00c0c303033ccc
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0f8cf3c008cc2f30bcf3
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 765276477
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33003103c7c0c00c0c303030ccc
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f7002c0fbcf3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 5888476477
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd303003100c0c30f0c0c31
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff3c0080330fcc00f
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 8448476477
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30cf0cf3c300f0cffcc0300cc3c333f30f3cc03f30c3cc000300c0c00f3033cc0ff30
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fdff3c400fdcf3c7ccf10f3c4fcf1c33c700f1033c700313fc33ff0c003c4ccf1
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f0b03c230f08c0023f3f7fcfd00f083cfd333f7ccfd033f730fd3c3f7f0fdc33f73cfd
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffcfcf33f33cfcfc3f3c0fccc3f30cfcc03cf
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 18688476477
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f4031f0c7c3000c0c3030300f1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 835676477
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4c0c00c0c30c030031
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce000b00233383f3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 838876477
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd00c703100c0c3030300f1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 842076477
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfccec00b00e33383f3
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 851676477
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d03f40f13c30031c3c4c0c0c3000c00c0c30c03330c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff303cf0f30fccc0e33380c2000b002c30bcce
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 858076477
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff433d03f70fd0fc73f1ccc40f1c3c403d
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3800ec038c0e3c0b0c2c008c02cc0b3c2
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc0f3c3cc3f3cf38fcec338ccef33bfce
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 867676477
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfec008cfe0fcc0fd03c70f1f03003030c0c0c00c70fd
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 874076477
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef00bc3e33f83f3
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 890076477
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fdc0080fdc3f43fd00c40f100c0c3030330f1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fccffefff83f3f3f83fecf08fc233fb3fe
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2176476477
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4c0c00c0c30c030031
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f3000b0020fccff3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 3456476477
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd00c703100c0c3030300f1
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8576476477
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d03f40f13c30031c3c4c0c0c3000c00c0c30c03330c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcfccff3303c0f3c3cc0c2000b002c3083f3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14976476477
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3c0083f33fcc0fd03c70f1f03003030c0c0c00c70fd
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 16256476477
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3c0083f33fcc0fdc3c7c3d00c403030c0c0c03c70fd
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1027676477
noncomputable def c272tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x32060355b3ca2259f00000a0c00014f549283000050d56cf2800000f5490c00000500000a0c0000000000c00a185000003008963000000c00c81800000a0c
noncomputable def c272tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x54513d54ca7444a8956cf5952258c0035606c00544f55329d1f2a20000d6543207c355b3ca0a8963d54dd303207c355b28f052a255b3d654
noncomputable def c272tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 604315007242024) c272tlll c272tllr
noncomputable def c272tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1f44a3d54dd8800528f5537620544a3d54dd8845128f553762207d13d54ca747d144f55329d224513d54ca7459f44f55329d0a8913d54ca74
noncomputable def c272tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x182860000d515000000003140400005490c50114a180003545582860000050159f28f553762207ca3d54dd8814a1800001405f28600000501
noncomputable def c272tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 602851228573064) c272tlrl c272tlrr
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 303814130584180) c272tll c272tlr
noncomputable def c272trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2a24554dd44a624515537512959f4554dd44a607d1553751291514554dd44a51451553751290000156cf54540005553751290054554dd44a5f45155375129
noncomputable def c272trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14a0000060258c8156cf7d84a89655b3d57d58c8156cf55f512a2553751593207d54dd44a4a8960000df3114a8954dd4565f2a255375159
noncomputable def c272trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 604316213137705) c272trll c272trlr
noncomputable def c272trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x163200000d85645129b3d58939f44a6cf5624e89129b3d58938a8960d56cc3e59f2800001808a89600000c0e00529b3d58898544a6cf5624e
noncomputable def c272trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2258c6cf5538314a89b3d54d6d12a26cf5535b7ca89b3d54d6d67ca00355b1b00001b3d5240c014a00355b1b8182800d56c6e07ca00355b1b
noncomputable def c272trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 571514121708142) c272trrl c272trrr
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 569589972862466) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548132316304661) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd56db3d500354f55355b3cf5490000c0000), (unpackWindows 30 3 6 0x7ca8912a214a8963203207e259f32060a8962a24607d159f4624517d14514511514401518963207ca59f2a060a89129f44a45128544a00529f28660a185286000140000), c272t⟩
theorem c272tlll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlll.values = true := by
  decide +kernel
theorem c272tllr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tllr.values = true := by
  decide +kernel
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 604315007242024) c272tlll c272tllr (by decide +kernel) c272tlll_closed c272tllr_closed
theorem c272tlrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrl.values = true := by
  decide +kernel
theorem c272tlrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrr.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 602851228573064) c272tlrl c272tlrr (by decide +kernel) c272tlrl_closed c272tlrr_closed
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 303814130584180) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trll.values = true := by
  decide +kernel
theorem c272trlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trlr.values = true := by
  decide +kernel
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 604316213137705) c272trll c272trlr (by decide +kernel) c272trll_closed c272trlr_closed
theorem c272trrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrl.values = true := by
  decide +kernel
theorem c272trrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrr.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 571514121708142) c272trrl c272trrr (by decide +kernel) c272trrl_closed c272trrr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 569589972862466) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548132316304661) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1030876477
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d232812a8c000de54002b6356a82a8c0000a040000003281000a0001430002b5e950c0000000060146280001800000d7a46000028df36a8
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x554db1adb015556c6b6c0004daf483000156bd20c055006f99b01540000c080554dafb2600011ab5e54aab3e6d8bd2aad1ab62f405555afb26
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65460117) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6c6a37cead8cdb1ab5f36bc037c6ad7cdad7a40018000), (unpackWindows 4 3 5 0x15455180028000), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65460117) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1034076477
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a438d6ec0002be2950c000a38d5ea00003e29180000000006014628000180618a0000600002800050c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x930c000e25400045232812a8c000e2564c3000028156b238d55719ac8e3555c2a8c0000a040000003281
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1763367410608) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15557c74995a9000060e66a4000183805500003022ab51adf3272ad46b7cc993351adf3275260000302
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd49801c6a6c00055f1483015401c6a6f5950071d56cab4000e51a4cd00039462ab51abe51b5260071d56
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488489502270) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74119317) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38d6af880718d5ef8a40018000), (unpackWindows 14 3 5 0x24cd655a2ab4cd655acb35256a5a93359500aa930c55180028000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1763367410608) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488489502270) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74119317) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1043676477
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000a37c5aa0002b5f26a82a8c0000a04002800050c0000000060146280001800000d7a4600002b5e950c
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55006f89b015526be49800045af483000126bd20c05500003022a8c000de540003e2d7950000f935e5405545af926
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1af90df1935f16bc037be4d7c5ad7a40018000), (unpackWindows 4 3 5 0x15455180028000), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1050076477
noncomputable def c276tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x107507400d56cf2841d41d0000002830000015b3d524a0c00000500355b3ca0000001b3d5243000000000000000c0052861400000030074a1850000000c00000014000000a0c
noncomputable def c276tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1d41041b3d56d2740054106cf55b49d0541041b3d56d2744104106cf55b49d1075074000355e6c15041d0d56cf5951041074355b3d65475041d0d56cf5950000541b3d56d274
noncomputable def c276tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5918960292976212) c276tlll c276tllr
noncomputable def c276tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1074a1800000d5150000000000031404000000f5490c5010052860000035454014a180000005011507506cf55b49d1041d41b3d56d2747507506cf55b49d1074a18000000501
noncomputable def c276tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x541055b3d57605d41d40355b3d57500015055b3d57604541d40355b3d57515075000355b74c5041d4000d56dd317507500000037585041d40355b3d575
noncomputable def c276tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 14322750741) c276tlrl c276tlrr
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1185858591921721972) c276tll c276tlr
noncomputable def c276trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1041d5800d56cc3e00014a55b3d58098000015b3d58102a15075600355b30f800052800000060241041055b3d57605d4104156cf55d8141d41055b3d57605d41d28000000602
noncomputable def c276trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7507506cf5604128541d41b3d58104a4107506cf5604129d41041b3d58104a0054106cf5604128541041b3d58104a4104106cf5604129075041b3d58104a
noncomputable def c276trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 92475970031690) c276trll c276trlr
noncomputable def c276trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x107504956cf5606e15041255b3d581b904104956cf5606e75041255b3d581b9d41074355b3105a00541d0d56cc4168541074355b3105a41041d0d56cc416801504956cf5606e
noncomputable def c276trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x41d41d55b3d56d0d04107556cf55b4375041d55b3d56d0c01507556cf55b4300000055b3d5240c000528000355b1b75074a0000d56c6c54107556cf55b43
noncomputable def c276trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1185862048344838266) c276trrl c276trrr
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2108203045341943894) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 378588333744676225) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0x355b55b3d50000d50d56cf6cf549000003000000), (unpackWindows 20 4 6 0x41d41d75041d41041d15041d00541d75075041075015075041d41075041041041015041000541000015075074a00014a41d286005286000005000000), c276t⟩
theorem c276tlll_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tlll.values = true := by
  decide +kernel
theorem c276tllr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tllr.values = true := by
  decide +kernel
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5918960292976212) c276tlll c276tllr (by decide +kernel) c276tlll_closed c276tllr_closed
theorem c276tlrl_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tlrl.values = true := by
  decide +kernel
theorem c276tlrr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tlrr.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 14322750741) c276tlrl c276tlrr (by decide +kernel) c276tlrl_closed c276tlrr_closed
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185858591921721972) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trll_closed : every (GhostNGram.checkLocal c276M c276S 3) c276trll.values = true := by
  decide +kernel
theorem c276trlr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276trlr.values = true := by
  decide +kernel
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 3) c276trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 92475970031690) c276trll c276trlr (by decide +kernel) c276trll_closed c276trlr_closed
theorem c276trrl_closed : every (GhostNGram.checkLocal c276M c276S 3) c276trrl.values = true := by
  decide +kernel
theorem c276trrr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276trrr.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185862048344838266) c276trrl c276trrr (by decide +kernel) c276trrl_closed c276trrr_closed
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 3) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2108203045341943894) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 3) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 378588333744676225) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1053276477
noncomputable def c277tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0003c300f0303c03330000c030300f0c03f30
noncomputable def c277tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f0ccfc03cf0033c30cf0333c33cf0
noncomputable def c277tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c277tllll c277tlllr
noncomputable def c277tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330330c0fc30300c33fc03ff0cffc03c0c
noncomputable def c277tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3330ccc33330f0cc3033030cccc3300ccc
noncomputable def c277tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c277tllrl c277tllrr
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c277tlll c277tllr
noncomputable def c277tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff330fcc33f30f3cc3f33033ccccf300fcc
noncomputable def c277tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c400f1c03c703313ff330031c30c70f31
noncomputable def c277tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c277tlrll c277tlrlr
noncomputable def c277tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc70ff133fc733f1c0fc4c3f10cfc40ff1
noncomputable def c277tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33f700fd033f70f3dc00f70c3dc0cf400fd
noncomputable def c277tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c277tlrrl c277tlrrr
noncomputable def c277tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c277tlrl c277tlrr
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c277tll c277tlr
noncomputable def c277trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0230008cc0230c0b0ffdc0ff4c3fd03ff4cffd
noncomputable def c277trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3038c00ef0038000e33308c3c233f0b000e
noncomputable def c277trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c277trlll c277trllr
noncomputable def c277trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3bc30e03c3b030e3303bcc0e00c38c30e
noncomputable def c277trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3803cec0f38cccef3c38c0cef033bccce
noncomputable def c277trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c277trlrl c277trlrr
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c277trll c277trlr
noncomputable def c277trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf0033300cfcfce03f3b0fce33f380033
noncomputable def c277trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf3c333f0cccc333c0cc0c33c30cc3c33
noncomputable def c277trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c277trrll c277trrlr
noncomputable def c277trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cf3f333fccccf333cccc0f33c3ccc3f33
noncomputable def c277trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcc0ff300fcf03f330fcf0ff3
noncomputable def c277trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c277trrrl c277trrrr
noncomputable def c277trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c277trrl c277trrr
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c277t⟩
theorem c277tllll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllll.values = true := by
  decide +kernel
theorem c277tlllr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlllr.values = true := by
  decide +kernel
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c277tllll c277tlllr (by decide +kernel) c277tllll_closed c277tlllr_closed
theorem c277tllrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllrl.values = true := by
  decide +kernel
theorem c277tllrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllrr.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c277tllrl c277tllrr (by decide +kernel) c277tllrl_closed c277tllrr_closed
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlrll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrll.values = true := by
  decide +kernel
theorem c277tlrlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrlr.values = true := by
  decide +kernel
theorem c277tlrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c277tlrll c277tlrlr (by decide +kernel) c277tlrll_closed c277tlrlr_closed
theorem c277tlrrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrrl.values = true := by
  decide +kernel
theorem c277tlrrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrrr.values = true := by
  decide +kernel
theorem c277tlrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c277tlrrl c277tlrrr (by decide +kernel) c277tlrrl_closed c277tlrrr_closed
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c277tlrl c277tlrr (by decide +kernel) c277tlrl_closed c277tlrr_closed
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trlll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlll.values = true := by
  decide +kernel
theorem c277trllr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trllr.values = true := by
  decide +kernel
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c277trlll c277trllr (by decide +kernel) c277trlll_closed c277trllr_closed
theorem c277trlrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlrl.values = true := by
  decide +kernel
theorem c277trlrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlrr.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c277trlrl c277trlrr (by decide +kernel) c277trlrl_closed c277trlrr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trrll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrll.values = true := by
  decide +kernel
theorem c277trrlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrlr.values = true := by
  decide +kernel
theorem c277trrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c277trrll c277trrlr (by decide +kernel) c277trrll_closed c277trrlr_closed
theorem c277trrrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrrl.values = true := by
  decide +kernel
theorem c277trrrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrrr.values = true := by
  decide +kernel
theorem c277trrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c277trrrl c277trrrr (by decide +kernel) c277trrrl_closed c277trrrr_closed
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c277trrl c277trrr (by decide +kernel) c277trrl_closed c277trrr_closed
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1059676477
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x314045286000005015ca1800001406150d0034de646a150f75168d052a14d93d44c51a85364f51d0d7970d364f2800014f4c9283000050d364f2800014000028300000000003002861400000c0000003d32430035e5c00002830a8543dd45a34
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x2150d64f7517b0052800d3646de5ca0034d91b50d7800035d39a8540d364d3e8546993dd8518000064f4c9030052993d38498014a00000602797280000180800004d93d31514a1800034c5572860000d31550d79364f7574a8540d364d3e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1284556033) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x64f7434d964f4c00d34d93cf4c90000c0000), (unpackWindows 14 3 6 0x51a8452a150d7a151a35e5da8542a152150d79728014a5ca185286000140000), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1284556033) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1066076477
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa300038950000000ca0400045232812a8c0000a05b998e35b34b66638d6cd26d30000281000a38d5ea0002800050c000af8a5431a6280001800000000060146280001800000f8a46015998e35b34
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33368071a9b000157c520c0550071a9bccda01c735a76c80039c62ab31abe71b33b0071cd6566638d5afad99800068e015557c729b336800030200011abe25405500003026e660001a3a6dc80039c6
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2667980011669) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38d6af880718d5ef8a40018000), (unpackWindows 13 3 5 0x4ed99b72556733b5b336e66accf33680aa9b4c55180028000), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2667980011669) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1075676477
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000a37c5aa0002b5f36a82a8c0000a04002800050c0000000060146280001800000d7a4600002b5e950c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55006f89b015536be69800045af483000136bd20c05500003022a8c000de540003e2d7950000f9b5e5405545af9a6
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1af98df19b5f16bc037be6d7c5ad7a40018000), (unpackWindows 4 3 5 0x15455180028000), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1082076477
noncomputable def c281tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0303ff0cffc30ff0000c0303003fc0cff0
noncomputable def c281tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff303fcccff330fccccf30f3cc03f30cfcc
noncomputable def c281tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c281tlll c281tllr
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff4c3fdf0ff403fd303f7c0fdc0ff400fd0ffc73ff1c3fc400f1c03c40ff133fc700fd
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c281tll c281tlr
noncomputable def c281trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f08f3c203f0833c233ff7cffd3000b33c2
noncomputable def c281trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ff8c0fe0ff0b3fc23ff0bc0fe
noncomputable def c281trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c281trll c281trlr
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcc3ff3cffcf0ff33cfcc0ff333fcc33f3c0fccc3f3f3ff80ffec3ff8cffe00fcf33f3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c281t⟩
theorem c281tlll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlll.values = true := by
  decide +kernel
theorem c281tllr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tllr.values = true := by
  decide +kernel
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c281tlll c281tllr (by decide +kernel) c281tlll_closed c281tllr_closed
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trll.values = true := by
  decide +kernel
theorem c281trlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trlr.values = true := by
  decide +kernel
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c281trll c281trlr (by decide +kernel) c281trll_closed c281trlr_closed
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1085276477
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccc3f3333cc0c03033cc3cf30cff00ffc00ff0000c03030c3fc33ff0
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc400fdc3fc4cff10ffc400f1c03c4ffcc0ff333fccc00c40ff1
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffe33ffbc3fec0ff8c3fe03ff8c0fef03f8cffd03ff70ffd3000803fe
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffccfff3c3fcccff30ffcf33f33cfccc3f300fcf03f30cfcc0ff3
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1091676477
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff103fc70ff1003c40031c00c700f13cf3033ccccf33000c000c030300c033f3cc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f300fccc0cef033b03f30000800fdc03f4fff10ffc73ff1fffc4c002
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1094876477
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc0cf3333cc3cf30f0cc000c030300c033f0cc
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc7f3f103fc733f1003c700f10cfc4f3f1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc002c00f400fdc03f4fff1f3fc43ff1cffc7fff1
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcf03f330fcfc0f33033bc0ce303cc03f3
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1098076477
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c70031003c40ff1fcf3333cc3cf30300c000c030300cf300031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f300fccc0cef033b03f33000b00fd0000bfff1cffc4fff1003f7000e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1114076477
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33300c000c030300c03033cc
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc7c0f1003c700f1303c40ff1
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c286tll c286tlr
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcf03f330fcfc0cefcc08c0ce00fcf3302300083302003f73ff13ffc7fff1c03f4f302
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1123676477
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c70031003c40ff13cf3033ccccf30300c000c03030cc033f3cc
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f3f0fcc03f3303fbc0fec0fcc00fdc03f4fff10ffc73ff1fffc4c002
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
