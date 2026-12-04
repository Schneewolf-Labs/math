import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c984M : Machine 4 := unpackMachine4 117239267
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe0009a54003e6ea69500000008a04ed40059a5c3b50f56697000066ea2813b50013d5400000b375480000acdd5200000b3191c00000000400ed400001000000acc6470ed43d4f550
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da2cdd0ac076ab3742b6a28a7a9f99a8a00027e66a2827a9f98076800040b00240166f1800380598b6000ef5662d8000004538201da27ab284076a9eaca100017514e080093d59bc6
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809612961) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf56402cab37166ef53c027e6ea53d427a80010000), (unpackWindows 4 3 5 0x1da76a00038000), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809612961) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 117239327
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0cf00f00fc030c0f00030000030003003300
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33f0cc3303cc0c3330cc030c0cf030f0c
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7f3100f4c3df0c4331ff3003130c4f31
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0cf03fc0fcc3f3f8c0303c80fe33fbc03
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 117239347
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c403130c4fcc0f333ccff3330ccf0300cc300000c0033000f030cc
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0ff03f3fbc03330c0fefcf40f20cf4f31fcc4c3d3cf4cfe
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 117239367
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330c00f03300000300003033c0
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3133c7c310cc4f31ff300310f333cc3f30c31
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20cf83323ccbf323cf4c323fc7ff130f7c32
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3ff0fffef00ff03f3f83fefcf80fe33f8ffe
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 117239387
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c0f0303ccc000f03c30000003c000f3003cf00
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3100f3000313c0c7c0ccf3033c30cf3c33cccc
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe0fcf400f2033c83c3d03cc4ff310c0f4333d
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0cf0c33f30c0f033c00cfc033cc0cff03
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 117239427
noncomputable def c989tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f03fc00f00cc0f3033c0fc033003c00c000003000f0030c0
noncomputable def c989tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70313ff03fccff3ffc33f3f3cc3f333c30f3c3c3cf3cfc
noncomputable def c989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c989tll c989tlr
noncomputable def c989trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40f2ccf7c3d0cf4f3dc0f7f3100f7331f0c43313cc4c3d
noncomputable def c989trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc3330cf03fc0fcc3300ccfef3f80fe33cbcf2c3fbc03
noncomputable def c989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c989trl c989trr
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tll_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tll.values = true := by
  decide +kernel
theorem c989tlr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tlr.values = true := by
  decide +kernel
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c989tll c989tlr (by decide +kernel) c989tll_closed c989tlr_closed
theorem c989trl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989trl.values = true := by
  decide +kernel
theorem c989trr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989trr.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c989trl c989trr (by decide +kernel) c989trl_closed c989trr_closed
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 117239467
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0f400f20c3f8003100003c00000ff0f031
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 117239527
noncomputable def c991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0f3003c0cf030c00003000cc00cc0
noncomputable def c991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff03fcc0f333cc3f33fc
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c991tll c991tlr
noncomputable def c991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cf4f3dfcf7f31f0c43313cc4c3d
noncomputable def c991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff0333fbcfef00ccc3
noncomputable def c991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c991trl c991trr
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tll.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tlr.values = true := by
  decide +kernel
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991trl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991trl.values = true := by
  decide +kernel
theorem c991trr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991trr.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c991trl c991trr (by decide +kernel) c991trl_closed c991trr_closed
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 117239587
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00f20c3f8f003000c4f03100003c00000ff0303d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 2680439207
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0f43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8ffdfff40f2f3f43fdf0f70fd33f73fd
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfe3fcbff2f3c83f2cfc80fe
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 3960439207
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c0c4c31000300000c7c31
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff7032f3f43fd30f7c3d33f73fd
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fb03e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffffbc030ffb3fe3ffbc0f
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 5240439207
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f233cbcf23ff7ffdf3f43fdcff40f2
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3fe3ffbffe33fbcfeffc80fec3f83fe
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cf003f00ff03cccf
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 10360439207
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc31f330000313c0c7c30000003c000f3003c0c0
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff430fd0f3f43c3d003c40cf10c0f400fd
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c30fe0f3f83c3e00fc8003e0c0f8033e
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf30f0c33c3c0f3cc0c300f3c03cfc0f
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 11640439207
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c4f331000c4f031030c7c300f0303cc0000003c00000c03ccc0
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf3f00cf30300c3c3cfe3c00c00f20f0f403fd0c3f80c03
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 15480439207
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f7c310fc4031000300030c4c3d
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33fbcfe03c83f203fbc03
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 16760439207
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf0c83fd33f7cfd3ff7c310fc4031000300030c4c3d
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffcfefff80fe0fcbc3e33fbc03
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 18040439207
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4c3d33f43fd30c7c31000300000c43f1
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff3fbc030fc80fe33fbc3f
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21880439207
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4c3d33f7cfd30c7c31000300000c43f1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33fbcfe03c83f203fbc03
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 23160439207
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff40f233f43fd3ff7c310fc4031000300030c4c3d
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe03f8cfe0ffbc03
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 2683639207
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c703d30f7031000300000c4c31
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8ffd33f7cfdcff7ffd
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80fecfc8ff2ffcb0fe
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c03f00fc0f
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 3963639207
noncomputable def c1004tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7031000300000c4c31
noncomputable def c1004tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb032f3f4ffdfff40f2
noncomputable def c1004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1004tll c1004tlr
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33fffecff8ffef00fcfec3f8cfec0fb3f23fcbff203f83fe
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004tll_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tll.values = true := by
  decide +kernel
theorem c1004tlr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tlr.values = true := by
  decide +kernel
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1004tll c1004tlr (by decide +kernel) c1004tll_closed c1004tlr_closed
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 5243639207
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfdc0c4c31000300000c7c31
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2fff40f2c3cbcf2
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000c3fec3f8cfef3fb3fe
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cfcf3c0cf003f00ff03f0cf
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 10363639207
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c7ccc0000c7c30000003c000f3003c0c0
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc833fd003c830fd3ccc4303d0f0f43cfd
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1006tll c1006tlr
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f33cf30f3c33cf00f3f00cf3033f03c03fe033f83cfe003f8303e0f0f8333e0c3f8f003
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 11643639207
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d0f0f4fc31000c4f0313ccc7c300f03000c0000003c000f3003ccc0
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cf3f33c0c0f3f00cf3030cc3c03fe0000c30fe003c80ff20f3f8f003
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 15483639207
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfd30c7c31000300000c4c3d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3ff3f83fe0fc80fe33f8ffe
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 16763639207
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8cfd3ff7c3230c7c31000300000c4c3d
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcff0ff8ffe03f8cfef3fbffe
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 18043639207
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd3ff40f230c7c31000300000c4c3d
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fcffe33fbcfe0ffbffe
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 21883639207
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd03c8cfdf3f4ffd30c7c31000300000c4c3d
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcff0ff8ffe03f8cfef3fbffe
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 23163639207
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd3ff40f230c7c31000300000c4c3d
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fcffe33fbcfe0ffbffe
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 2686839207
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d3c0c7f0310c0f7003100003c000000c4c031
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cb00f2303cbc0fd003f700fd303f400f2
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf003fc00cf0fecc3c830fecc3fbf0fe
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc3cf00f3f03cf30f3c33cf
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 5246839207
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cf0000cf0030003c303d003c8003100003c0003c0c430fe
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 7806839207
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c400313c0c40c3103c03cf0000003c000f3003c3c0
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3c00cfc033fc0c30fe0c0f43c3d003c83cfe
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 15486839207
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c830fd3c3f7f0fd3c0c7f03100003c000000c4303d
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffcf03f3c3fbf0fe3c00ff03f
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 16766839207
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff003c830fe3c00cf03100003c000000c4303d
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 18046839207
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f800f20c3f8f0fe3c0c7f03100003c000000c4303d
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0fffc00cf03ffc0fff0ff
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 21886839207
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffc03ff3cffcf00303fc830fe3c3fc3ffd0c0f433fd3c0c40000f0000003103fc400f2
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 23166839207
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff20cff43ffd003c8f03100003c000000c4303d
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf3ff03ffcf0ff0cff83ffe3c00c03ff
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 197239527
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf3c33cc00f0fcc0ff300033cc3303c0c00330300c0000030000303003cc0
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d3c0f7f3310c0f7f03d0ccc4c331f0cc73031300c7c03100cc4f331
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c3bc30e30038fcf2ff3cbc00e033c8f0f2fc3c800f2fccf7c0320c3c83cf2
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc3ff30ff0c30c30cf0c30f30ffcce3c00c3ccef03380cce3f33bf003
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 20686839207
noncomputable def c1022tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc0cf3030cc033303ccc030303c0c00000000c0c03000cc0
noncomputable def c1022tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc7033130cc7c3310c0c73031ff3000031c00c40331
noncomputable def c1022tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c1022tlll c1022tllr
noncomputable def c1022tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf4c33df0cf4333dcc0f4033d3ccc7f3310c0f7033d
noncomputable def c1022tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cbc0f2033cb0cf2003cb00f2fccf40032f00c8c0f2
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1022tlrl c1022tlrr
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1022tll c1022tlr
noncomputable def c1022trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3bc00e00c38c30eff3c8000e0f3cb3cf23f3c8c00e
noncomputable def c1022trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33bccce0f33b3cce0333b0ccec0338c0cef0338ccce
noncomputable def c1022trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1022trll c1022trlr
noncomputable def c1022trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330f30c33c30ff0c30030f00c30000f00033c00c30c3
noncomputable def c1022trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfc033fc0cfcc33fff30c003f0f30f3cc33f30f003f
noncomputable def c1022trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c1022trrl c1022trrr
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1022t⟩
theorem c1022tlll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlll.values = true := by
  decide +kernel
theorem c1022tllr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tllr.values = true := by
  decide +kernel
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c1022tlll c1022tllr (by decide +kernel) c1022tlll_closed c1022tllr_closed
theorem c1022tlrl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlrl.values = true := by
  decide +kernel
theorem c1022tlrr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlrr.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1022tlrl c1022tlrr (by decide +kernel) c1022tlrl_closed c1022tlrr_closed
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trll.values = true := by
  decide +kernel
theorem c1022trlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trlr.values = true := by
  decide +kernel
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1022trll c1022trlr (by decide +kernel) c1022trll_closed c1022trlr_closed
theorem c1022trrl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trrl.values = true := by
  decide +kernel
theorem c1022trrr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trrr.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c1022trrl c1022trrr (by decide +kernel) c1022trrl_closed c1022trrr_closed
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 213239207
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf303f03cbc032003cbc0ce0f0f4303dcc0f4003100000f300cc0c73c3d
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 216439207
noncomputable def c1024tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12bba274003b2ee5950000cbba27400032ee28100000000401683800028100000008a040038002595
noncomputable def c1024tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17714e08eb4000038200000114e08008c98cbd101d6c632f44008b18cbd101d72632f44008964cbd1
noncomputable def c1024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541898145) c1024tll c1024tlr
noncomputable def c1024trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x469263197811a318c65e3ae926319780004997746000ec65dcb8003965772e0000c65dd18eba318c65e
noncomputable def c1024trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22595e8ec075c997a3b0023265e8ec075b197a3b0468593197811a00b265e01d6000102c008b197a3b
noncomputable def c1024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012025050718) c1024trl c1024trr
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1010391079198) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x595e4cbb1970164cbb8b26498c631800140010000), (unpackWindows 5 3 5 0x1101d675a00038000), c1024t⟩
theorem c1024tll_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tll.values = true := by
  decide +kernel
theorem c1024tlr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tlr.values = true := by
  decide +kernel
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541898145) c1024tll c1024tlr (by decide +kernel) c1024tll_closed c1024tlr_closed
theorem c1024trl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024trl.values = true := by
  decide +kernel
theorem c1024trr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024trr.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012025050718) c1024trl c1024trr (by decide +kernel) c1024trl_closed c1024trr_closed
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1010391079198) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 222839207
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2f0f703203c8c310000031c0c4c3d
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03f3c80cec338303
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 229239527
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0033cf0c00f20fcf7c032f03f80031cc0c7303c00000f3c0f03f0303d
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 245239207
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033cf0fc032003cbc0fecc0c4303d00000f3c0000c43f3d
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 14331639207
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cbc3d33f7cfdc0c4c310003c0000c4c3d
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0fec3fbc03cfc8ff233cbcf20fcbff2
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 254839207
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2f0f703203c8c310000031c0c4c3d
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03f3c80fec3f83c3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 405239227
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c3330000030000c030c0
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cc4c3d3cf40ce
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 408439227
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f0c00c70c00003000cc00c0c
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cc4c3d3cf40ce
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 414839227
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f0c00c70c00003000cc00c0c
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c303fc0c0ce30f4f3d03cbc03
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 437239227
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c3c30031c3003c00003000cc033c0
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30c0f23cc4c3d3cf40fe
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 446839227
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c3c30031cc030c000030000c033c0
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0c0fe30f4f3d03cbc03
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 405239267
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c43c0c000c730310fc00300c00000330003c000c0c
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc433f1ccfc43ff1cc3c43cf1cccc73f310c3c73cf1
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303380f3233cc800f2330c80332030f43c3d300c8c332
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0c33033cc0c3f0333f38f00300f38c3ce03f38fc03
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 408439267
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7303d00cc43331cccc7330c000c7300c00000300c0cc333031
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30cfcc303338ccce3c00c0cf2333c800f2cccf4c032303c8c0ce
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 414839267
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc73031cf0c73331030303c0c000000c000c0300031
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3d0ffc73ff10c0f433f1cc3c43cf1cf3c733f1
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ce003c8c0ce333380f32330c8033230cc8cf32
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033cc0c0f030fc0cfc0303f38cfce3c00c3303
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 386039287
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0303c8003c00c03100f400c0000c003030c3d
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 386039327
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330f40f230300000030031
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 386039347
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f40f2300c031000000c303003d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 398839367
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000cc3d0000c0c00c40f2
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 405239367
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c800e00c40003030c3d
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 408439367
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c800e00c40003030c3d
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 414839367
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000cc3d0000c0c00c40f2
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 437239367
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30c03e3cf40f2f00c0310cc4c0c00000c03c30c3d
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 443639367
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c803e00c40003030c3d
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 446839367
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0303c803efc0c03130f4c0c00003003c30f3d
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1666039387
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c40003030c3d
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 2946039387
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c40003030c3d
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 5506039387
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00cc3d0000c0c00c40f2
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 8066039387
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c40003030c3d
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 9346039387
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c40003030c3d
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 11906039387
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00cc3d0000c0c00c40f2
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 14466039387
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c03f03c8003300c03100f400c0000c003030c3d
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 18306039387
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003300fc0300c4c3d000000c30300f2
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 20866039387
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc033cf40f2fc0c0310cc4c0c00000c03c30c3d
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 22146039387
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff0fc0f20fcbc0303c4c3d0000c0c00c4cfd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 23426039387
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03cbc0300c40003030c3d
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 24706039387
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300fff0303cbc03030c03130f4c0c00003003c30f3d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 405239447
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7c31fcc4cf10cf0f3c000030030f0031
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc333383ce30f4f3d03c8fce
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 408439447
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1fcc4cf1f3c4031f0c433c0000c3c3cf0331
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fc0ccc3f30c3ce3f380f20cf4f3d333bc03
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 405239467
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c00c433c0000c3cf0f0f3c
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cccef338cf2f0f7c3203cbcf2
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 408439467
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf4031f0c4c3d0cf0f3c0000c3cf0f3f3c
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fccef00ccc333cbcf2fcf7c3203c8cce
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 437239467
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303c8c3df0c8cfe00c4ffcfff3c3c0000c3c0ff3c31
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 386039527
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cf3d03cbf030cc40fc00c4c3c00003c03cf0c3d
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 2946039547
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf2f3f40f2f3c80fd30f7c3d00c400030f3c3cc0c4cfd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 5506039547
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f403103c403d00f0c3c0000c00f003c3c
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc03f00cc0f03c83f203f4cfdf3f7003
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 8066039547
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c3f233f40f2f00c0f130f4c3c000003c00c40fd
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 9346039547
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f0fc8cfd03c8c0330f40f100f4c3c000003c00c40fd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 11906039547
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003f00c00f30f40fd0000c3c00c40f2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 14466039547
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2f00c0310003c0030f0c3d
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 18306039547
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00cc3d0000c3c00c40fd
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 20866039547
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40310fc4c3d33f03fc0000c3c03f0ffc
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f3ff40f20fcbc3f
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 22146039547
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00cc3d0000c3c00c40fd
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 24706039547
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3d3cf4f3c000030030f0031
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 405239567
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc303c80cef00c03130f4c3c00003003cf0f3d
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 408439567
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc303c80cef00c33130f4f3c0000c3c00c4f3d
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 414839567
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc3033bc030c0cc3d3cf4f3c0000c3c00c40f2
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 437239567
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00c0f203fbf0330f40310cc4c3c00003c03cf0f3d
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 446839567
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ffc3fc0c0fef00fcc33cf403130f4c3c00003003cf00f2
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1666039587
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030fcc3f00cf3d03cbf0300c433c3cf003c000030030f0c3d
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 2946039587
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403100f4c3d30f033c000030000f0f3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf0303c8c03f00ff03
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 5506039587
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000fc03003cc3d0000c3c00c40f2
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 8066039587
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf03cbc03fc0c03130f4c3c00003003cf0f3d
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 9346039587
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf03cbc03fc0c33130f4f3c0000c3c00c4f3d
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 11906039587
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cff00c303fc0cc3d3cf4f3c0000c3c00c40f2
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 14466039587
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03cbc0300c400030f0c3d
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 15746039587
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03cbc0300c400030f0c3d
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 18306039587
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d0000c3c00c40f2
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 20866039587
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0c0f2f00fcc330f40310cc4c3c00003c03cf0f3d
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 22146039587
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc3f2f00c0ff3ff4c3d33f40310000c3c0fc40f2
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 24706039587
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fff30fc03fc0c3c33cf403130f4c3c00003003cf00f2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 517239527
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc433c00c4c3103030c00003000cc0003c
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3033bc03fc0cc0e30f4f3d03c8f0e
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 517239587
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c4c3133c40fc000300000f03fc
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03030c0ce0cc80f230383ce
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21006839207
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4331fcc4cf13f000310000cc00f03c31
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38f3203c8c0e3cf4c32ffc4c3d0cf4332
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff03030f0c3c00fc0333383ce3f3b303
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffff0f03f0f0f3c33f0f33f
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 533239227
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c40000030c3d
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 533239247
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c40000030c3d
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 533239267
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4cf13fc4c3d00c4c3100003000030f31
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33c380ce0cc80f230383ce
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 533239287
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cc4c3d3cf403100003000030c31
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c303fc0c0033038f0e033bc03
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 533239327
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c40000030c3d
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 533239347
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c40000030c3d
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 533239367
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cf0e03c8c0e0338f3d3cc4c3d00c40000c0000c30c4032
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 533239387
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4f3130f403100003000030c31
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0ce03c8c0e3c38003
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 533239427
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c0f20038c0e00c403d0000c0000f0c3d
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 533239447
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff033c380f230380ce30f4c313cc403c000030000c4f3d
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 533239467
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f3c00c7c31f0f033c000003c30f0f3c
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc0e333bcce33cbcf230cbc3203c8c0e
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 533239487
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038c0e300cc3d000003c00c40f2
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 533239527
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf0e03c8c0ef00c33130f403c00000c000c4f3d
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 533239567
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c400000f0c3d
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 533239587
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323fc4c3d3cf4031000030000f0cf1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c0c3f30fc033038f0e0f3bf03
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 536439207
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038c0e300cc3d000003100f40f2
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1822839207
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0330f400000c40f2
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 8222839207
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0330f400000c40f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 21022839207
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc033038f0efc0cc3d3cf403100000c00cc40f2
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 565239227
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f8031000000c0330c3d
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 565239247
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3d0cf4f3d00c433100000c0033003d
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc0330f833e3cfbc03
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 565239267
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff030cf803e30f8f3e3cf433130f40cc00000c000c40f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 565239327
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00cc3d3cf40cc000030000c40f2
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 565239347
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00cc3d3cf403100000cc0cc40f2
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 565239367
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d33c4ff130f403100003c00330331
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30c3fe03c8c3e3cfbc03
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 565239387
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc4f3130f403100003c00330c31
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30c0ff03f30c0fe03c8c3e3cfbc03
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 565239427
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f40f230f80fc0003c0030f0031
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 565239447
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400003f0c3d
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 565239467
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400003f0c3d
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 565239527
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf033cf433130f40fc00003c000c40f2
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 565239587
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d33c4ff130f403100003c003f0331
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0c3fe03c8c3e3cfbc03
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 14648439207
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3ef00cc3d0003c0000c40fd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 8254839207
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0cf3d03c8031000030030f4c3e
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 21054839207
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0cf3ef00fcc303c8c3d3cf403100003c00cc4c3e
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 1877239207
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc403130c730000030000c030c0
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303fc033cf40f2033bf03
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 1880439207
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc70c00003000cc00031
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303fc033cf40f2033bf03
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 1886839207
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30c4f3130f70c00003000cc00031
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303c3030338003f00ff03
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 1909239207
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c4331c3003c00003000cc033c0
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff30ffc3303fc033cf40f203fbf03
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 1918839207
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c313cc4c3dc3033c00003000cc00031
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3c3ff0cc0f0c0ff0303f8003f00fcc3
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 4437239207
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc40c31cf0c733310fc00003100000330003c033031
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f73ff10c0f40c3d0cfc733f1cc3c43cf1cf3c43ff1
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f38c0ce3333803ce03cc8cf32330c8033230cc800f2
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cff030c03c0c0f0cc0cf30333f38f0033f00c3f03
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 4469239207
noncomputable def c1136tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf730310c0f7303d3cf0000310000033c0ccf030031
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2cc3f4c032f00cb3f3d33cf7cf3d0fcf430fd
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c1136tll c1136tlr
noncomputable def c1136trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0fc0fe3c00c33c3c0fc8c3f2303cbc0f200fc8c0fe
noncomputable def c1136trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f33c3fcf0f0fc3c0f0f0c03f300f3c03f0f0f
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1136t⟩
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tll.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tlr.values = true := by
  decide +kernel
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trl.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trr.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 8258039227
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c40000030c3d
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 8258039247
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c40000030c3d
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 8258039287
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00cc3d000000c00c40f2
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 8258039327
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c40000030c3d
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 8258039347
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c40000030c3d
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 8258039387
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00cc3d000000c00c40f2
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 8258039427
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f2300fc0300c403d0000c0000f0c3d
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 8258039487
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003cc3d000003c00c40f2
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 8258039527
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff0303cbc03f30c33130f403c00000c000c4f3d
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 8258039547
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c3f233f40f2f00c0f130f4c3c000003c00c40fd
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 8258039567
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400000f0c3d
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 8258039587
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030c303fc0fcc3000cf3d03c8031000003c30f7c03
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
