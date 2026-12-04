import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part114
noncomputable def c131M : Machine 4 := unpackMachine4 856217497
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5dea3c7173010abb1c5cc5deb3c726e177abb1c9b8042b3c726e010a8f1c5cc5dea3c726e177a800058c042a3c726e010d8000180000000006016938000180042a000163010abb1c9b8
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10acf1c72d5deb3c71cb410abb1c72d042a3c71cb577a8f1c72d5deaec71cb6ab48003c1d855601e38940000003201042b3c7173177acf1c5cc00000032046f558078e25
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613493290444) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x800018380080000db20020000f1b6155f278e5dbd57c9e3976ab480003828557c7639740086393c55aaef8e4f154008638ec550001c7621040007278841aaef8e3b156f55f1d8e5d
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2155f278bf3bd57c9e2fce155f1d8bf3855601e2fcef558078bf3bd57c762fceabbe393ae28556000120eabbe38eae2aaee000eb88008638eae200218e4eb8af558000483
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147498722) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 493633) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x278e3b1c1e39c9e38ec0078c7278e380018000), (unpackWindows 8 3 5 0xaaeebbd410a8010bd570aaeab48000), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613493290444) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147498722) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 493633) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 920217497
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xef0cc0cd00c80f2000430100c0c3030f00c1
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 88233237
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc04c010c04f0100070f03030c3000c303003c3001
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303033800ec03b0ce03c8032c0c80cdcf04fc1c3370f2
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 88233257
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c073010304c0c00040f000c0c30c3c3001
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03033b0ce0c0c0f2c3cb0cd3f040cd00c800e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 88233277
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c073010304c0c00040f000c0c30c3c3001
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f0ce00380ce0c0f03203cb0cd3f040cd00cb0f2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 88233297
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c073010304c0c00040f000c0c30c3c3001
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f003033b0ce0c0c0f2c3cb0cd3f040cd00c800e
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 88233457
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c103070c13c04301cc07f01c004c3c00040f000c0c30c3c3c01
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03c33800e033830303c8032c0c80cd3f07fc1c3370f2
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 88233497
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0130f0001c0040f000c303030c30f0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307f010c073013c040c1
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb03203c80cdcf04fc1ff070cd
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03c0380cec338303
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 152233217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c03200380c100c0c3000040cd
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 216233237
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1303000100c303030c3001
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f00e0c0f30303cb0f2c334032c0c800e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 216233257
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f0f200c80f200380cd03070c1000403030c0c0cc0070cd
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 216233277
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30400100c0c303033001
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0f200cb03203c800e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 216233297
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30400100c0c303033001
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c00e00c80f2c3cb003
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 216233457
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0040c1c30400100c0c3030f3001
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0f0f200cb03203c800e
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 216233497
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400100c0c3030f3001
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c00ec0c80f2c3cbc03
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1560233217
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 2840233217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 4120233217
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 7960233217
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9240233217
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 14360233217
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0c0c0c303040cd00c0c300004032
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 15640233217
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c300004c01
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c0c800e0c0cf03
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 22040233217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0c0c0c303040cd00c0c300004032
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 408233217
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc383030cc83cd00c800e0304ff00004f3000c0c3033c00cd
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 472233217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc383030cc83cd00c800e0304ff00004f3000c0c3033c00cd
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 792233217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c004c0100c0c300007c01
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc00ec334032c0cb00e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 856233237
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1f0040c1c304001c004c3000c3030f030c01
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf00e0ccf33333cbcf2c334032c0c800e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 856233257
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30400100c0c30f033001
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc00e00c8cf2f3c8333
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 856233277
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400100c0c30f033001
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc00ec0c8cf2f3c8333
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 856233337
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38333033403233cbc0c000400c00c0c3030300c1
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 856233457
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0040c1c30400100c0c30f0f3001
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfcf200cb03233c800e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 856233537
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0001f3f03fc3ff3c3c03f03f000c0c3030f0cfc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383333fc800e03380f233c80cd03043c100c83f2
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 2200233217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3040cd03070c133070013004c3000c30300007c01
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cf33fccccf3c03833300cb032003b333
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 3480233217
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3000040c1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf330038333cccff33
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 4760233217
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc33700100c0c3000040c1
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf330038333cccff33
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 9880233217
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0f003833333ccc0d033400100c0c300304032
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 11160233217
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bc0d0334032030400d00c0c300004c0d
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303fc33f03803330cc333
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 16280233217
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c300007c01
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333c0c800e0cccf33
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 22680233217
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f340c10334ccd33c0ff000c0c303cc0001
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3f0ccccf30cc800e0c38ff3
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1048233237
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83cdcf3703203373c13f04cc103070c10f070cd
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33cf3b0ce0f38333cc3b00e0c3b3f2c3c83f200380ce
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1048233257
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330ccc3030f0c03330f033c0f3000c0c3003c0ff0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100370c10f073c1cc04f0100070010c040c1
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f20cc80f2c3c83cdcf340cd0c3730dc334032
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330f3b3ce0c380cec338033
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1048233277
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04f0103070c130043013f30001c007301
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1048233297
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0400cd00c043f0c0000400c10c03033f00ffc030f0000c03030033c0330c
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3303cc033303cccccf303338000e0033800f203f340032033c8c033
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1112233217
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc383330cc83cd00c800e0304ff00004f3000c0c3033c00cd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1176233237
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c333c0300ccc0333030000c0c0300c0c0c0f0
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3073301003040301000043001cc0043301
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2300c800f2303c8c0cd0cf0733c1003340032
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc0cce00038c00e30338ccce
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1176233257
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0337c0c10033700c1f000400c1303070001fcc300001ccc3000300c0c0330c3cc30c001
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c333c0cccc333c003bfcf2000380333cf3cbccf20f3cb0cf2c00c80cf2333c8fcf2
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1176233277
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1003343301000040301ccc07300c0cc333030000c030300c033330c
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf333303338ccce00ccc0cf2333c800f2000c8c032303c8000e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1176233457
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x148b287732bc594cc40000000c804000000a711000f16532900038074cc4000000006000eb8000180cbae000060332b8074cc4
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6548b2974f970003a5dbe5c000e974f99522ca5d01f348b254657cd22c95195f20029d2407c800395195f2000e5440070003a5d
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33420257097) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e64ca46ecaf970000baa3e643a46ecaf990e91bb2be6400014380070000baa00003a44e08002000050e3e640001438f970000baa
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x95f3165232c07c80748bb95f201d22ec07cc5948cbccaeca459980004594483000e3a4599b32b8e91666000eca4599800000748bb
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270939057074) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52990850) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1165003a32911d2348b00018000), (unpackWindows 10 3 5 0x257c80f9ccaf7cc8f995f2e3e5c00380038000), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33420257097) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270939057074) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52990850) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1176233497
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3343cd00040c10c34ff030f0f3000c0c3033c0f3c
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3f0cc333fccccce3f3800e0cc80f20c38033
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 23064273237
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04001c004c3000c30303030c01
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce30fc00ec0380cec0c80f203f70fd00cb0f2
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 23064273257
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0400100c0c303033001
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00380cec3380f203f70fd00cb0f2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 23064273277
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100c0c303030301
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00380cec3380f2c3f4032c0cb0f2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 23064273457
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f01000700100c0c3030f3c01
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e033b0cec0c80f203f70fd00cb0f2
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 24472273217
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0f0cc3f03040fd00c0c300004032
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 24728273217
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff400103040fd3cc0cf000c0c300cc0ff0
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0cc3f0cc800e0c38f3f
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 25112273217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe33f4ffd00c80c100c0c3000040fd
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 25176273217
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f400100c0c30f0c00c1
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bc32003bcfdfcf40fd33f4032
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfcf30fcfc33f338fceff38cf3
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1304289297
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x130fc030cccc33003f0000c300300c0c303f0
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03073f0100304cf01300040f01c3c043f01
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c188tll c188tlr
noncomputable def c188trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30032003f700fd000c83fc103f070fc133f073fc1
noncomputable def c188trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003f03ce30f3b000ec0fc8c3f20003803ce
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trl.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trr.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 2584289297
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03073f0100304cf0103c070f010fc0400010c33330ccc0fc000300c0c003f030fc30001
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00fc0f38c3ce0003b03f230fc803ce000c800fdc03f43fc1c3f04cfc1cff0403f2
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 3864289297
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03073f0100304cf0103c070f010fc0400010c33330ccc0fc000300c0c003f030fc30001
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003f03ce30f38000ec0fc8c3f200f3b0032c03f40032cff070fc133f043fc1003f403f2
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 7704289297
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf38c00f00fc800fd000c8000e00304000103c0403f0000c030300c3300fc1
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 8984289297
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eab800384c03aa000e132aab800384c000001cdae2aabcdb36a8baaf36cdaa00004db36b8baae01cdaa00ea80736a8aaae01cdaa2aab8000180000000006000ea8000180baae00006000eacdb36a8
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xea8e68541aaae0021506eab80085410000d999c44000000671100003999c440ea8008541000039b4806eabb66d84c0000000c8040eab66d84caaae39b6132eab8e6d84caaaed9b6130000366d201
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62963243084) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x70000a9a55d4d9b6774002000030e55d439b677557500039dd755439b6775d55366d9dd001cd9b675400700039d5001c39b6756aabb668541baae39a15040eab668541baaed9a1505d5500039dd
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15784db343755e001cd0ddd584db343755e0000103c0024db33367560000103dd58007343755d536cee895750073ba2755536cee895750000ba2001d36cea69d550000ba2755401cee880020073336
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879521946) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932269811009) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 7 3 5 0x1755eaab81d5001caba9d550000), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62963243084) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879521946) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932269811009) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 10264289297
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc033f03cfc00ff00c3c0f0f0000c030303c0c003f0
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c103f0400fd0ff30000100f3033cc03f300f01
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8333203cc83f32000c830320cff40ffd0fff40332
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf3003c00cf0003803ce03f38c0cf
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 14104289297
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac1375dd7000eadd775c0ac1201dd7000ea80775c04c1375dd70000000736b8000175cdae2b04800018000000000601304800018003aa000060130480775c0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe6d2010000b9b4805304aeeb85cac12bbae1700000003201ac12000e1713048eeb85c03aa3bae1300eaaeeb84c4c12000e172b048eeb85c
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62948128844) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x70eeb9d5001cbbae7560982eebba57560bbaee9400700039d57560000ee960980eebba500003999c440002e667118260000ee95d580eebba5
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20985d774af756175dd2bdd58000048f826001dd2bdd5800774af000801cccd80025d73336001c0002a680070073a9a001d75cea6a098000048f
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536871694) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26385) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee01deeb980735dd63bac0018000), (unpackWindows 7 3 5 0x755d584130001d58253048000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62948128844) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536871694) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26385) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 15384289297
noncomputable def c195tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc033f0ccfc00ff000fc303f0000c03030cc0c0c3f0
noncomputable def c195tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3330cc00f3303ccc0330c0cc0ffc33ff00033030cc
noncomputable def c195tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c195tlll c195tllr
noncomputable def c195tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0040001c0004300133f303fccccf300fccc3f333fcc
noncomputable def c195tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc1c03040fc1c3f073f01c3c04cf010fc0400c1
noncomputable def c195tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c195tlrl c195tlrr
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c195tll c195tlr
noncomputable def c195trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff430fdcc3f433fd003f700fdcff04303dcc0f4c0fd
noncomputable def c195trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc803f2c0fc8c3f2cfff40032c3ff4cffd0fff4c032
noncomputable def c195trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c195trll c195trlr
noncomputable def c195trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ff0fce33f38003fc0f38c3ce33fc8000e00f380fce
noncomputable def c195trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff30ffc0fffc3ffc03ff003ff00ff303ff03ff
noncomputable def c195trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c195trrl c195trrr
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c195t⟩
theorem c195tlll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlll.values = true := by
  decide +kernel
theorem c195tllr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tllr.values = true := by
  decide +kernel
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c195tlll c195tllr (by decide +kernel) c195tlll_closed c195tllr_closed
theorem c195tlrl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlrl.values = true := by
  decide +kernel
theorem c195tlrr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlrr.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c195tlrl c195tlrr (by decide +kernel) c195tlrl_closed c195tlrr_closed
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trll.values = true := by
  decide +kernel
theorem c195trlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trlr.values = true := by
  decide +kernel
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c195trll c195trlr (by decide +kernel) c195trll_closed c195trlr_closed
theorem c195trrl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trrl.values = true := by
  decide +kernel
theorem c195trrr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trrr.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c195trrl c195trrr (by decide +kernel) c195trrl_closed c195trrr_closed
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 20504289297
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01003043fcc0c33033cc0000433f003fc030f0000c0303000fc03ff0
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03f00f380fce303fc03f203fc80ffd003f403fd000c8000e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 21784289297
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xea8e6d84cabaa39b61300ea800384c03ab36cdae2aeacdb36b8abaa000e1300ea80736b8abaa01cdae2aea8000180000000006000ea8000180000001cdae00004db36b8
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeab676729abaad9d9ca40ea8e7672903aa0059ca6aea8016729abaa39d9ca4000000671100003999c440000e6d201abaad9b613000000032010000d9b48040003666711
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63005186124) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000030e001c0002a68007366d9d5001c39b6755d570e6d9d5755cd9b6756aeab669541001c000e756aea8e69541abaa00255040ea8e6954103aad9a5505d5700039d5
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x756001cd2ddd584db34b7755c01ceb69d574db3ada7560000123c0020073336000936cccd9d550073b26001d36cea69d550000b26755536cec99d570000ada
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879521946) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62948152641) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 5 3 5 0x55d503aaeab80070000), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63005186124) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879521946) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62948152641) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 15384289397
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004ccc3f30001cfc0ff000c0c300fc0c0c
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c10c073013c070c1
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff7032
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3cec0380cec33b3ce
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 16664289397
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3030cc3c333f0cc00fc0f00c000c03030fc0c3f00c
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c8f0fdfc3f40032003040fc1fcf30000103c0400fd
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fff3f20003803ce00fc833f20c3c8f0f2fc3c8f3f2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33ffc0fc033f0ccfff33f
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 2584289497
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0304ff01003070f01f00040f01f3c0400010c3f330fcc0fc000300c0c003f0f0fc30001
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00fc0f3bc3ce0003b03f2f0fc803cec00cb00fd000c8ffc1c3f07cfc1003f403f2
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 3864289497
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbfb6000e79000000797c00436000e7921b98079ea8000000006026a3800018004360000603db98079ea8
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4363cf5b340000f28811dcd4000f2740000f2f20185fd9eb6fb3d7f67adbec0000000c8040000008811
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256198636) c201tll c201tlr
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbfae3cf68dfdb9800050f042e3cf68dfd7a0079476000801e50fa17a007947686e6000143e17f0079da2002000036880080079da2dcd40000e0810b8f28f51bfae3ca3d440080003ced0008000103bd7f0079da2
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3293584807629) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e7a01e40018000), (unpackWindows 11 3 5 0x1ebfa17f5fdb04377f5c10bfb7386e600437350000), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256198636) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3293584807629) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 15384289497
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff3f3fc3c3f3f0fc0cff0f3f0fcfc33030000c0303000fc030fc
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfdf03f400c103f07f03d00007f0010fff0fffcffff00f01
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff2000380032f00c803f20fff4fffdfc3f4f3fdfcff7fffd
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffcf3fffcffc3fff3c3fff0ff03f38f03ffc0fc33ff
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 16664289497
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc100004f3fcfcff00f01fc3f030fc3c3f3f030000c0303000fc033fc
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3c0fff00e00f3bf03f00fc80032fc0c8f0fdfc0f400fdfc3f4000e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 20504289497
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf38f03f00fc800fd000c8000e00304000103c0403f0000c030300c3f00fc1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 21784289497
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff400fd0c3f400c1000040f0103f040ffc00ff033fc03fc000300c0c003f00c3f03ffc
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc3fff3c3fcf03f0c3fc33ff00f380ff200038003203ff43ffd00fc80fce
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 88297297
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f073013c040c1000700100c0c303030301
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e033b0ce00c80f23f040fdc3f70f2
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 152297297
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f073013c040c1000700100c0c303030301
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e033b0ce00c80f23f040fdc3f70f2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 216297297
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f073013c040c1000700100c0c303030301
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e033b0ce00c80f23f040fdc3f70f2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 280297297
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f073013c040c1000700100c0c303030301
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c00e033b0ce00c80f23f040fdc3f70f2
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 408297297
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec00c0f203f403200383010304c0c00c0c3000043c1
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 472297297
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1cc04f0103070013004c0c00c0c300004301
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cec00f0f200380ce00cb0323f040fdc3f40f2
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 728297297
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f073013c040c1000700100c0c303030301
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc00e033b0ce00c80f23f040fdc3f70f2
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 792297297
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1cc04f0103070013004c0c00c0c300004301
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cec0cf0f200380ce00cb0323f040fdc3f40f2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 920297297
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c13c07f01c3070010c04c0c00c0c300007301
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33033b0cec0cc0f2c3cb0fdff040fd00c800e
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1112297297
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc10f040c1cc04f01c3070013004c0c00c0c300004301
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33b033003b00e033b03203cb0fd3f040fd00cb0f2
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1176297297
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc00e0338cf200c80f2f3c83c10c040c1f03003030c0c0c00040fd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 88297497
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c13c04301cc07f013004001c004c3000c303030f3c01
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03033b0ce00380f2c3cb00e00c80fdc3f4fc10f073c1ff07032
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 152297497
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c13c07f0103070010c04c3c00c0c300007301
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00f0f200380cec3f40323f07fc103f40f2
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 216297497
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c13c07f0103070010c04c3c00c0c300007301
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc03c3c800e0338032c0c80fd3f07fc1c3f40f2
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 280297497
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c13c07f01c3070010c04c3c00c0c300007301
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc03033b0ce000c0f2c3cb0fdff040fd00c800e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 408297497
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcef00c0f203f403200383010304c3c00c0c3000043c1
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 472297497
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33bc0303c80fd00c800e0f043010304c3c00c0c300004c3d
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 536297497
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330380ce03c80fd00c800e0f043010304c3c00c0c30000403d
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 792297497
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f07f01cc04f010307001f004c3c00c0c300004301
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc33c3c800e0338032c0c80fd3f07fc1c3f40f2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 920297497
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcef0cc0f203f403200383010304c3c00c0c3000043c1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1304305297
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307ccc00c0c303330001
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f2c3f40320fc8ff2
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2584305297
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307ccc00c0c303330001
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f2c3f40320fc8ff2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 3864305297
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307ccc00c0c303330001
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f2c3f40320fc8ff2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 7704305297
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0320fc800e00040c100c0c3033300fd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 8984305297
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1f33000100c0c303333001
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff200383f2c3f4032c0cb3f2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 10264305297
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f0003803ce0c0c830fd000c803f200304000103c04f030000c030300c33000fd
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 14104305297
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307ccc00c0c303330001
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2003b3f2c3f40320fc8ff2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15384305297
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010307ccc00c0c303330001
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff200383f2c3f4032c0cb3f2
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 16664305297
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3040f010fc073f010c33330cc000c030303c0c00001
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc000e00f38c3cecc0c803f20c3f730fd000c8c3f2
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 20504305297
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f20ff403200380c13f300013fc003030c0cf033300fd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 21784305297
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c01f0040c1f33000100c0c303333001
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ec0fcff2ffc800ec0c83f203f70fd00cb3f2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1304305497
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13007c010307cfc0004c3000c303033f3001
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ef03cff2ffc800ec0c83f203f70fd00cb3f2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2584305497
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307cfc00c0c3033f0001
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2003b3f2c3f40320fc8ff2
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3864305497
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0040c1c307cfc00c0c3033f0001
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2003b3f200cb0320fc8ff2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 15384305497
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007c010307cfc00c0c3033f0001
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff200383f2c3f4032c0cb3f2
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 20504305497
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0320fc800e00040c100c0c3033f00fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part114
