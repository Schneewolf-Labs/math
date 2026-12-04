import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c319M : Machine 4 := unpackMachine4 11654245567
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303cccf30c00003000cc033c0
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83f130c8f3100c4c310cc40f1
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c319tll c319tlr
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c30f000c303033ccce3038f0e3fcbf3233cbcf2ffc8fce
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 11657445207
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0c0f3033c0f0f130cb031000003103c4c0e
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 11660653207
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf330c0cfcc0cc0e0c0cf03c0cb0f1c037031000003103c4c32
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 11660693207
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330c0cf30c8c0e0c0c00dc0340310000c0003c7032
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 11660733207
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f70310000c0000c40f1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ccc3033f30330c8c0e0c0cf03
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 11660773207
noncomputable def c324tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc73c03f00cc000000c0c3003c0
noncomputable def c324tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf43f1cfc40f10cc73313cc70f1
noncomputable def c324tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c324tlll c324tllr
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233c8f320ccb33203cb032cff4032c3f433dccf40fd0ff4c32
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c324tll c324tlr
noncomputable def c324trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc38c0e0c3800ecfc8ff2ffcb00e
noncomputable def c324trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfce000c3ce033b0ce333b3ce
noncomputable def c324trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c324trll c324trlr
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3c0cf0c3f30fc33f3c3330c3c3030c303cc0cf03c30cfc3
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324tlll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tlll.values = true := by
  decide +kernel
theorem c324tllr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tllr.values = true := by
  decide +kernel
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c324tlll c324tllr (by decide +kernel) c324tlll_closed c324tllr_closed
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trll.values = true := by
  decide +kernel
theorem c324trlr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trlr.values = true := by
  decide +kernel
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c324trll c324trlr (by decide +kernel) c324trll_closed c324trlr_closed
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11663845207
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f303c00c3033c0f0f130cb031000003103c4c0e
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 11670245287
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30380030c0c0f1000000c00c4c32
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 11670245487
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3c0c0cf0c0cc0e300f303c3c703103c703c000003c00c4c32
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 11676653207
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c00e30383030034032000003103c4c32
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 11676733207
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf0038c0e0c0c03d00c80310000c0003c4c32
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 11686261207
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0cc3e0c0cf0330340f1c3c40310003c00c0c4c32
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 11686269207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800dc034c0dc0c40f10003c0000c70f1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cfcc0cf0330c8c3e0c0c0c3
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 11686277207
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3c0c0cf0c0cc3ec00f30330340f1c3c40310003c00c0c4c32
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 11686301207
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3230f830303c400d0003c0000c4c0d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 11686309207
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30f8c3200f830330340f10037c000000c0000c4032
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 11686317207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3e000c30303c4c0d0003c0000c4c32
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 11686333207
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8c3e0c0c0f10003c0000c4c3d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 11686341207
noncomputable def c337tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2db9c1ddc38b6e677770e2ab9c1ddc38b6e7d7430e2db9c1d0c38aae7d7430e2ab99dddc38b6e677430e2db98007c38aae677430e11b9800010000000000402ab98000100aae6001f0e2ab9c1d0c38
noncomputable def c337tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x175580f8acddd56000ab3408d8002acd002dd7776e400b1ddddb9002d07776e57558002acd002d07436e4004000ddb9002c77436e6aba8000589b6e7d7770e0000000228146ea000162400b75d0db9
noncomputable def c337tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936136391736) c337tlll c337tllr
noncomputable def c337tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2dbaf5d05e1b6eb0741786abaf5d05e1b6ea7741786dba80075e1aaea7741786abac1d05e105b6eee2b35755bbb8acddd56eee2b37755ba18acd05b603e2b35755ba18acd05b6e862b36aba80075e1
noncomputable def c337tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdd5603bbb0816d80eeec2023600026d9755800099edd56000267975580eeec2dd560000e0adbaf5dd5e15d560000e0adbac1dd5e1b6ea7775786abac1dd5e1aaebd775784002800068a
noncomputable def c337tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936312550881) c337tlrl c337tlrr
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802523470541) c337tll c337tlr
noncomputable def c337trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae403dd56eeba7d816dbbae9f605b6e83a7d9755ba0e9f6dd56e83a7d9755bbae9f6dd5603ba7d816dbbaeec25d5603ba7d9755bbaeec2dd56e83bb0816dba0eec2dd56eebbb0816d80ee9f6
noncomputable def c337trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb6ebd741cbeaba9ddd72faaebd741cbd1bac1d072fb6eb0741cbd1baf5d072fb6ea7741cbeaba9dd072f46ea7741cbd1ba800772f0000e83ac8eaba800772fb6ea001dcbeabac1d072f
noncomputable def c337trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 55063) c337trll c337trlr
noncomputable def c337trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16dba0e857dd56e83a15c08dba0e85705b603ba15f75580ee857023603ba15d755ba0e857b6ebd775cbeabaf5dd72f46ebd775cbd1bac1dd72fb6ea7775cbeabac1dd72fb6eb0775cbd75580ee857
noncomputable def c337trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d0775dbc00b75dd76f002dd741dbc00b41d076f0011d741dbc00b1ddd76f002c7741dbc0003baeb5b00107741dbc16dbbae857dd56eeba15c08dbbae8570000e83ad6c00441d076f
noncomputable def c337trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603561777239) c337trrl c337trrr
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1218325632815) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603560074946) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xebbb0774eeef5d083a07741dd73a0e01dc00340038000), (unpackWindows 10 3 5 0x16d811b002d6dd51bad575dd56baac0040000), c337t⟩
theorem c337tlll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlll.values = true := by
  decide +kernel
theorem c337tllr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tllr.values = true := by
  decide +kernel
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936136391736) c337tlll c337tllr (by decide +kernel) c337tlll_closed c337tllr_closed
theorem c337tlrl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlrl.values = true := by
  decide +kernel
theorem c337tlrr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlrr.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936312550881) c337tlrl c337tlrr (by decide +kernel) c337tlrl_closed c337tlrr_closed
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802523470541) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trll.values = true := by
  decide +kernel
theorem c337trlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trlr.values = true := by
  decide +kernel
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 55063) c337trll c337trlr (by decide +kernel) c337trll_closed c337trlr_closed
theorem c337trrl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trrl.values = true := by
  decide +kernel
theorem c337trrr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trrr.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603561777239) c337trrl c337trrr (by decide +kernel) c337trrl_closed c337trrr_closed
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1218325632815) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603560074946) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 11686357207
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f70f130f70310003c0000c40f1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff03033f30330fbc030c0cf03
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 11686397207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8c3e0c0c0f10003c0000c4c3d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 11689445207
noncomputable def c340tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x247642ac4004000bab17d5e7642ac65579d90ab100000008a05f578007ab10000000040115780002817d5e0000a065578007ab1
noncomputable def c340tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x955f065eac65579d97ab10024765eac5f57c197ab1955f7642ac40095d90ab1955f0642ac40094190ab17d5f7642ac5f579d97ab1
noncomputable def c340tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153860631217) c340tlll c340tllr
noncomputable def c340tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeac832f0808a80007aeabea03b2f0812a80ecbc2abca0000e08002800058a7d5f765eac6557dd97ab10025765eac6afa800079e
noncomputable def c340tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16c40304aac831f7aafab2ec7de04aacbb1f7812a80ec7deabeacbb2f0812ab2ecbc2abea03b1f7aafab20c7de
noncomputable def c340tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80180464578) c340tlrl c340tlrr
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2484697777) c340tll c340tlr
noncomputable def c340trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4aac8320fc12a80ec83f022ac8320feafab20c83f0000c83248c08a80ec83f7d5e001d85e55780076170000002d85eafa80ec83f
noncomputable def c340trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11064195df579d90657955e764195c0091d906570000cbb252c0041d90657abeacbb20fc12ab2ec83f0000c83252d1579d90657
noncomputable def c340trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37231708223) c340trll c340trlr
noncomputable def c340trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d5e765d95e557dd906570025764195d1579d976570011764195d157dd906577d5f064195e557c1906570025064195df57dd90657
noncomputable def c340trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x95d97657455f765d95df57dd97657955f765d95e557c1976570024765d95d157c1976577d5f065d95c0094197657
noncomputable def c340trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566139770455) c340trrl c340trrr
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191787955799) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191719237143) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbb2f065cecbdd9083207641976320c01d8002c0038000), (unpackWindows 9 3 5 0x255abea04540094aaf7d5e8abc0040000), c340t⟩
theorem c340tlll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlll.values = true := by
  decide +kernel
theorem c340tllr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tllr.values = true := by
  decide +kernel
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153860631217) c340tlll c340tllr (by decide +kernel) c340tlll_closed c340tllr_closed
theorem c340tlrl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlrl.values = true := by
  decide +kernel
theorem c340tlrr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlrr.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80180464578) c340tlrl c340tlrr (by decide +kernel) c340tlrl_closed c340tlrr_closed
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2484697777) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trll.values = true := by
  decide +kernel
theorem c340trlr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trlr.values = true := by
  decide +kernel
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37231708223) c340trll c340trlr (by decide +kernel) c340trll_closed c340trlr_closed
theorem c340trrl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trrl.values = true := by
  decide +kernel
theorem c340trrr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trrr.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566139770455) c340trrl c340trrr (by decide +kernel) c340trrl_closed c340trrr_closed
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191787955799) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191719237143) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 11695845207
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3c0c303cc0ff0330fb0f130cb031000003103c7c03
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 11718245247
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03383030f0cc32000000c00c40f2
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 11721453207
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03383030f0cc32000003100340f2
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 11721493207
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03383030f0cc32000003100340f2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 11721533207
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce0c0c3c300f4c320000c0000c40f2
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 11721573207
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200f40fd0ff403100000c00f00331
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c3c3033c0ce33c83f23fc83ce
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 11750245247
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f80f2c3cb0310000c0c00c4c32
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cfc3033c3c30c0f3033c0f3c3
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 11750245327
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0c0c3c300c4c32000000c30300f2
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 11750245527
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffc00c433103f0cfc00003c030f03fc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c3c3033c0fe33c83f23fc83fe
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 11750245567
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f83030f0cc320000c3c00c40f2
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 11750245587
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f83030f0cc320000c3c00c40f2
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 11753453207
noncomputable def c352tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27999d94cb19e66001f2c4169800bcb105a676532c4000000228100000000402d3800001009e660000a04169800082d
noncomputable def c352tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2799ed9bcb105a7466f2c6799d19bcb105a7b66f2c41699d9bcb19e6746532c4169ed94cb19e67b6532c67999d9bcb1
noncomputable def c352tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97124961457) c352tlll c352tllr
noncomputable def c352tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb016cdd20010002f6cad3c80ecdd2ccf203b374b33c800099eccca0000e08002800058ab4de000162ad3c80009ae
noncomputable def c352tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xccf203b27b800b000b9eeb4f203b27bad3cb36cdd2b4f2ca3374b33cb28cdd2002ccdb374b33cb36cdd2
noncomputable def c352tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005795794) c352tlrl c352tlrr
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97039427521) c352tll c352tlr
noncomputable def c352trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb617ccf2cdb27b8000016c4039e66001d85c00b336c9ee002cca327bad3cb28c9eeccf2ca327bad3cb36c9ee
noncomputable def c352trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3cb36ca4fb4f2ca3293f33cb28ca4f002ccdb293c00b016ca4f05a6002d8fed3c80eca4fccf203b293c00b328ca4f
noncomputable def c352trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1555235) c352trll c352trlr
noncomputable def c352trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x169d1946670001b66ed6c1699d946679e66765199c0002d9bb5b0000b652d6c0005194b5b0001b652d6c000519bb5b
noncomputable def c352trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9e67b66d99e799d19b66705a7b66d99e7999d9b66705a7b65199e799ed9466705a6766d99c169d19b667
noncomputable def c352trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721349977703) c352trrl c352trrr
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520987581007) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2954283502) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6d9ba336766f6ca51943b28cdb1946016c01d8002c0038000), (unpackWindows 6 3 5 0x333cda79002d3ccc1698000), c352t⟩
theorem c352tlll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlll.values = true := by
  decide +kernel
theorem c352tllr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tllr.values = true := by
  decide +kernel
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97124961457) c352tlll c352tllr (by decide +kernel) c352tlll_closed c352tllr_closed
theorem c352tlrl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlrl.values = true := by
  decide +kernel
theorem c352tlrr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlrr.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005795794) c352tlrl c352tlrr (by decide +kernel) c352tlrl_closed c352tlrr_closed
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97039427521) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trll.values = true := by
  decide +kernel
theorem c352trlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trlr.values = true := by
  decide +kernel
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1555235) c352trll c352trlr (by decide +kernel) c352trll_closed c352trlr_closed
theorem c352trrl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trrl.values = true := by
  decide +kernel
theorem c352trrr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trrr.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721349977703) c352trrl c352trrr (by decide +kernel) c352trrl_closed c352trrr_closed
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520987581007) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2954283502) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 11753533207
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0c0c3c330f4c320003c0000c40f2
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 12239861207
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400df3000310000c003303031
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3333ccc0cf303b033cc34f0d30c8333
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 12262261207
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c40f1c3c7cc00003c003300031
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfccccf33033cc3ecc34f0d30c8333
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 12271861207
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c340f1c3c4c0df3000310003c003303031
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3333ccff3330fbc333c37f0d30c8333
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 12227069247
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc34032cc3700d0c34f0d00c4cccf333cc00000cc03033031
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3fcc3f3cfcfff303ccf33fccc33303cb0f2cccf0f3
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 12227069447
noncomputable def c358tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12cc33580004800bd3800127733580004fdccd60002277326b0008fdcc9ac00000000402338800099c0022002e6b0008b30c9ac
noncomputable def c358tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x119ffeeeb1046603bbac41199feeeb10466cfbbac4000619ab2500000008a04000017ab250000e66ac941198000a2d
noncomputable def c358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686904697473) c358tlll c358tllr
noncomputable def c358tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8cfacfffeea33eb99ffba8cfb867feea33e9ffffba000a000162a33e8007fba04678663ac633280003828ce80000e0a33e80fffba
noncomputable def c358tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3998483002df7317a800b330c5ea000005b920c00b000b5ea8cfa7733f8a33efdccfe28cfacc33f8800b1dcc5ea
noncomputable def c358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2422093119418) c358tlrl c358tlrr
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75624976049) c358tll c358tlr
noncomputable def c358trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc3311c0007dccc470467f73311e719fdccc470000773311c1199dccc470466001dc5e71980077170000002dc5e7199dccc47
noncomputable def c358trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2338ffee64f0022cfb993e338b3ee64f0023ffb993c0089fee64f9c66cc3311c00880ee64f8ce203b993e3389fee64f
noncomputable def c358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75618110535) c358trll c358trlr
noncomputable def c358trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c6603fdddc000398b8db0001862e36c11980ff7770466001e34e71980078d38ce2e66193c008e19864f8ce3866193c000016b8db
noncomputable def c358trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2719ffff7770466cffddde719b3ff7770467fffdddc1199fff7779c66e67dddc119e19f7779c67867ddde7199fff777
noncomputable def c358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75625002871) c358trrl c358trrr
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2342094415) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102335619) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x3fffb3ff3fff867dccf80ffc330e663ff733ee3fdc03b99867dcc3b98002c0038000), (unpackWindows 5 3 5 0x4e33046719c40088000), c358t⟩
theorem c358tlll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlll.values = true := by
  decide +kernel
theorem c358tllr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tllr.values = true := by
  decide +kernel
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686904697473) c358tlll c358tllr (by decide +kernel) c358tlll_closed c358tllr_closed
theorem c358tlrl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlrl.values = true := by
  decide +kernel
theorem c358tlrr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlrr.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2422093119418) c358tlrl c358tlrr (by decide +kernel) c358tlrl_closed c358tlrr_closed
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75624976049) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trll.values = true := by
  decide +kernel
theorem c358trlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trlr.values = true := by
  decide +kernel
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75618110535) c358trll c358trlr (by decide +kernel) c358trll_closed c358trlr_closed
theorem c358trrl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trrl.values = true := by
  decide +kernel
theorem c358trrr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trrr.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75625002871) c358trrl c358trrr (by decide +kernel) c358trrl_closed c358trrr_closed
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2342094415) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102335619) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 12227077247
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc370310c34c0c0000cc0f300031
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033cf3330c8333cccc0f3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 12227077267
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3033c0f330c833333cc0310c34c0c0000cc0f033032
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 12227077447
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5a6783b580004800bd400026783b5801699e0ed60059a03c34e2d6680f0d3800000000402d668000a9c059a0002ab2d668007d40
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ad076ad36d6b1e1ab350001076ad3400b41dab4db5ac03eacd400b1e1ab3500000008a04000017ab2505ac03eacd416b1e1ab35
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082310124161) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb59a03c1d5c16b1e0ec37b5ac783b0dc16680f0757b36a001e05c000000b8176d4a0000e08002800058a000005c120c00b1e0ec37
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5ac03c1bac16b1e0e6ebb5ac7839bac16b00f06ebb5ac001dbac00b000b6eb002d076276c16b41d89dbb5ad076276c00b1e0e6eb
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69044699) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121168100173) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf03c1c002c0038000), (unpackWindows 7 3 5 0x16b5816b0016b36b6b341668000), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082310124161) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69044699) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121168100173) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 12227077467
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf00c3c00cf00cccf032030cc00f300c3400310303430c00000033000c0f03032
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 12227109227
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd30c4f313c30fc030300313300f00c300c000003000cc033c0
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3c33303cc0cfffcbf32f3cbc3200c8c323cc8033
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 12227109287
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d33034300c0f0300031ccc0030c0000033000cf00330c0
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c033330ccc00f30f0c8c03330c343032030c8cc33
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 12227109447
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0310c0f03c3c000c430c00000030000f0003cc0
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c83032fc0c8030d3ccc4ff31000340032
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fcfcbfff2000cff0f2ff0cbf332ffccbfcf2
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c00cf0303c330f0fc3cf0cf
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 12227109467
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c3200c400d0c34fc030f0f000000c003300f3c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c0f30c3c0cfffc80333ccbf32f3c8333
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 12230341207
noncomputable def c367tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03c3000cc03cc0000003c0000c0003c00
noncomputable def c367tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c7cfc0000c43cc0f030030c0f3303c3c0
noncomputable def c367tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16128) c367tlll c367tllr
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0cbf0320f0c83032030f4033d3c0c83cf13fcc430f13ccc43c313f0c433310fcc4003d
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc38fc0e3cc3bfff2fcfc8fff23c03bfcf2fc3c8fcf2ffcc8f332fccc8ff323c3c8f3f2
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf0ff3cfccf3c33c3ccf0cf3c00cf03c3c3f0f00c3c0c3300ccc0c0f0cc3c30cf
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c367t⟩
theorem c367tlll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlll.values = true := by
  decide +kernel
theorem c367tllr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tllr.values = true := by
  decide +kernel
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16128) c367tlll c367tllr (by decide +kernel) c367tlll_closed c367tllr_closed
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 12239941207
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbae4000ae9400001b8ba50013bdbb10000000022815cae0001624004ba0ec4000127dbb100004800dc38000000004017248000100baea03bb100004c36ec40
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800068a05d600024d800bc36e5e1002fbdb97865758000382baee03b978400bba0e5e10001b762e941759dd8bd5002e003578400b9f6e5e1
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69045157) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x35c5d72b800772f000006b920c00041d04830001b74120c175c37bdba05d7bdef6e8175ba1bdba05d7b7436e817580fbdba05d67def6eaeb90000483
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x436e85f0001bdba17eeb900ee85f0000e83a17c1759f6e85f002f0dedcbc00bef7b72fbaee03edcbc00bba1b72f002e7dedcbc1759dd0acb
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202156335) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089163194) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x37bdc37b3ef6e86c07dedd0dedd0db8fb73a0e01dc00340038000), (unpackWindows 6 3 5 0x172bdd77002f75c81758000), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69045157) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202156335) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089163194) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 12262341207
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b8ba50013bdbb1000000002281baea0001624004ba0ec4000000000402eb98000100001200370e0004c36ec40
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001a2800bef6e5e15d560000e0800bba0e5e10001b762e941758002acd002e003578400bc36e5e1
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69045157) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35c5c00041d04830001b74120c175ef7bdba05d677436e8175ba1bdba05d70def6e800001ae483
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1bdba17c0003a0e85f00010dba17c00bef7b72f002e7741cbc00bba1b72f002f0dedcbc17580ee857
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211159172911) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100260645302) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdee1bdba1b3ba1bdba1b73a0e01dc00340038000), (unpackWindows 4 3 5 0x2f75d41758000), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69045157) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211159172911) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100260645302) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 12271941207
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb98002ba50013bdbb10000000022815cee0001624004c28ec40000000004017348000100001200370e0004d36ec40
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17580009b6002fbdb97867758000382000a0001a2800bc28e5e100014762e940006dd8ba5002e003578400bd36e5e1
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1805221) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x173b800772f0001474120c0006dd048300000035c5eeb9800048305d70a6f6e8175d37bdba05d7bdef6e800001ae483
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1bdba17c000428e85f00014dba17c1759dd0a4f002f0a6dcbc00bd37b72f002fbdedcbeeb980ee85f
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3147908911) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100321545658) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef74dee14dba143ba1bdba9b7428e01dc00340038000), (unpackWindows 5 3 5 0x2e77002f75cc1758000), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1805221) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3147908911) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100321545658) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 12227157247
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dc0c433dccf7c0c0000cc0f300031
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf33cfcf3033cf3330c8333cccff33
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 12227157267
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3033cc320ccccf300c433d0000cc0f033032
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 12227157447
noncomputable def c373tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e252d4805db894b520004ca52d4805db294b522f76ca52d48bdda03c34e2f768007d4000000000402f768000a9c05da0002ab0004800bd40
noncomputable def c373tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a041769e0ed60bdda783b582eda800028100130763520176c1d8d480012ec4b520176bb12d48bddaec4b522f76c1d8d48
noncomputable def c373tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261728107848) c373tlll c373tllr
noncomputable def c373tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee786aed417bc1dabb5bdef076aed417b9e1abb505ee03eaed6f7b80fabb50001296ae94000625aba50000ec6ae9400bc1dabb5
noncomputable def c373tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000162817bbb1abb5bdeeec6aed5b52800038205ef896aed6f7be25abb505ef296aed6f7bca5abb5002f896aed400bbb1abb5
noncomputable def c373tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3164974005) c373tlrl c373tlrr
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551269) c373tll c373tlr
noncomputable def c373trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdda03c1d5c17b9e0ec37bdee783b0dc17680f0757bb6a001e05c000000b8170001294920c00062524830000ec4920c00b9e0ec37
noncomputable def c373trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5eeec4a57ef7be25295f0000ec4a57c00bbb1295f0001894a57c00be25295f002f294a57c17bca5295fbdef294a57c17be25295f
noncomputable def c373trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77932895) c373trll c373trlr
noncomputable def c373trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2f2949bac17b9e0e6ebbdee7839baef7b80f06ebbdef076257ef7b80076eb0001076257c00bc1d895f05ef076257c00b800b6eb
noncomputable def c373trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdef0761baef7bbb126eb002f0761bac17bc1d86ebbdef8949bac00bbb126ebbdef2949bac00be2526eb05ef8949bac17bbb126eb
noncomputable def c373trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101949187819) c373trrl c373trrr
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263029127519) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1508483) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41d87625894a52900f03c1c002c0038000), (unpackWindows 7 3 5 0x17bdc17b8017bb6b7bb41768000), c373t⟩
theorem c373tlll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlll.values = true := by
  decide +kernel
theorem c373tllr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tllr.values = true := by
  decide +kernel
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261728107848) c373tlll c373tllr (by decide +kernel) c373tlll_closed c373tllr_closed
theorem c373tlrl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlrl.values = true := by
  decide +kernel
theorem c373tlrr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlrr.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3164974005) c373tlrl c373tlrr (by decide +kernel) c373tlrl_closed c373tlrr_closed
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551269) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trll.values = true := by
  decide +kernel
theorem c373trlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trlr.values = true := by
  decide +kernel
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77932895) c373trll c373trlr (by decide +kernel) c373trll_closed c373trlr_closed
theorem c373trrl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trrl.values = true := by
  decide +kernel
theorem c373trrr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trrr.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101949187819) c373trrl c373trrr (by decide +kernel) c373trrl_closed c373trrr_closed
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263029127519) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1508483) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 12227157467
noncomputable def c374tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5db894b520176ca52d48bddb294b520004e252d48bdda001f4e0004800bd4000000000402f768000a9c05da0002ab0004ca52d48
noncomputable def c374tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2281bdda776352017680eed60bdda03bb5800049dd8d480012ec4b520176bb12d48bddaec4b5201769dd8d48
noncomputable def c374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261728107848) c374tlll c374tllr
noncomputable def c374tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ef296aed417b9ddabb5bdee776aed400bca5abb505ee03eaed6f7b80fabb50001296ae94000625aba50000ec6ae9400b9ddabb5
noncomputable def c374tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x170483bdeeec6aed6eda8000382000a000162800bbb1abb5002f896aed417be25abb5bdef896aed417bbb1abb5
noncomputable def c374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263045151669) c374tlrl c374tlrr
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551269) c374tll c374tlr
noncomputable def c374trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2f294a57c1768007757bdda001dd5c0004a5295f002e03bb0dc17b80eec370001894920c0003b124830000002e05ef7b80eec37
noncomputable def c374trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7bbb1295f0000ec4a57c00bbb1295f05eeec4a57c17be25295fbdef294a57c000625295f002f894a57ef7be25295f
noncomputable def c374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101949188447) c374trll c374trlr
noncomputable def c374trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bca526eb05ee03b9baef7b80ee6eb002f2949baef7b80076eb002e776257c17b9dd895fbdee776257c00b800b6eb
noncomputable def c374trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b9dd86ebbdeeec49bac00b9dd86eb05ee7761bac00bbb126eb002f8949bac17be2526ebbdef8949bac17bbb126eb
noncomputable def c374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263045117675) c374trrl c374trrr
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31295839) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77931651) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3bb0ec4b1294a5201dc002c0038000), (unpackWindows 6 3 5 0x2f7b82f7002f7bb41768000), c374t⟩
theorem c374tlll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlll.values = true := by
  decide +kernel
theorem c374tllr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tllr.values = true := by
  decide +kernel
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261728107848) c374tlll c374tllr (by decide +kernel) c374tlll_closed c374tllr_closed
theorem c374tlrl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlrl.values = true := by
  decide +kernel
theorem c374tlrr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlrr.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263045151669) c374tlrl c374tlrr (by decide +kernel) c374tlrl_closed c374tlrr_closed
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551269) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trll.values = true := by
  decide +kernel
theorem c374trlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trlr.values = true := by
  decide +kernel
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101949188447) c374trll c374trlr (by decide +kernel) c374trll_closed c374trlr_closed
theorem c374trrl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trrl.values = true := by
  decide +kernel
theorem c374trrr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trrr.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263045117675) c374trrl c374trrr (by decide +kernel) c374trrl_closed c374trrr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31295839) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77931651) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 12230381207
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c403d30c4fc000c4f313300f00c300c000003000cc033c0
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3c0330ccc0cf303bcf2ffc8f3230cbc32fcc8f0e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 12227189247
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3330fcc0000cc03f00031
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc3f3033ccf230c8f3203c8ff2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 12227189487
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c403d0cf4cc00000c003c00cfc
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303fc0ffc3c3f303c80330ccc00f
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 12227197467
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30c8f3c00c403d3300fc00000c003c00c3c
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c0f30c3c0cfffc80333ccbf32f3c8333
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
