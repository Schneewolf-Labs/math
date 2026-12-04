import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c268M : Machine 4 := unpackMachine4 4639505217
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c01f0043f000c0cf0f3c0ff0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffdc0cbfc1f3043c13f043fd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcec3383cecf3b00e0fcb3f200380ce
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccc30f3c3c33300ccc33f0ccf33
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 5919505217
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc1fcf040fc10cf04f0c1fc304f3c1fc0040ff00c004f0f0000c030f0fc3c000c1
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00e03fc8000e300c83ffdcfff7c0323cff433fdccff730fdfff0430fd00ff7f3fd
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf333fc0cc3333000ccffcefff38f033f3f380fce33f38c3cef033803cef0f383fce
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3fff0f03c3ccff3f3fcc3f0ff0fcc03f330fccff3303ccc3f33ffccc0ff3
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 9759505217
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f010307c010004c013c043f03fc0cf000c00f0f3c3ff0
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0320ff4ffdfff403d30f4fc1f3043c1ff07c3d
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef3380ce0c3b30ec33b3f2003b0f2ccc80f20fcb00e
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ccff330c3cc33f0cffcecf38fce00cc333
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 11039505217
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c13007c013c043f03fc0cf000c00f0f3c3ff0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f200cb032ccc83fd3ff4fc1f3043c1ff07ffd
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcec3383cecf3830ecc38c0e003b00ef0380ce
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 12319505217
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304c01f004f010fc0ff000c0cf0f3c3ff0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcbffdc0cb332ff043fdf3043c13f04ffd
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cc3cecf38fcecc380ce003b00e0c3b0ce
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 14879505217
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c01f0043f000c0cf0f3c0ff0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff7fc1f3043c13f043fd
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3b3ce3f3b0ce003b00e03383ce
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3330cfc330ccff33
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 16159505217
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307c0103043f000c0cf0f3c0c01
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbffdc0c83fd0f04fc1ff04ffd
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c274tll c274tlr
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcf33f0cc333fccc0333f3bfce0f3b00e033b0cecf38c33
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 18719505217
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc10fc0c0100c0cf0f3c3c01
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b0320fc800e0ff4ffdff07c3df3f7ffd
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffce00ccc330f3b3cec338ccef338fce
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fffcc33f3cffcf33ccff3333ccff3
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 22559505217
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304c01f004f010fc0ff000c0cf0f3c3ff0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0cbcfd0ff4ffdff040fdf3043c13f04cfd
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf3b30e033b0ce003b00ec3c83f2cfc830e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 23839505217
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304c01f004f010fc0ff000c0cf0f3c3ff0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbffdc0cb332ff043fdf3043c13f04ffd
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf3b0ce333bcce0c3b30ecfc800ec0380ce
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 25119505217
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f307f01f004f010304ff0ffc3cf000c0cf00fc0c01
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb332fff7032c3c8cfd0ff4c3d3f07fc13cf4ffd
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330ccc0333f3bfce30cf0ce0f3b30ec03830e033b3ce
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfc3f3fccc0f30cfc0ff
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 8479513217
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3c040c133f4ff000c033033c0c01
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c380330fcf3f2c0cb332c3c800e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 11039513217
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc1f004f01fc04ff0ffc0cf000c00f0f3c0c01
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccb0f200cb0320cc83fd3ff7fc10f04fc133f7ffd
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b3cefc380cec33830ecc38c0e003b00ef038f0e
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303fc0f0f3ff330fcc33330cfc333ccc00f
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 23839513217
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc1f004f01fc04ff0ffc3cf000c0cf00fc0c01
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f2c0cb33203c83fd3ff7fc10f04fc133f7ffd
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcef3383cecf380cec33830e003b00ecc38cce
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3cfff3f0ffff330fcc33330cfc333ccc33f
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 8479681237
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c07c0c3007c01ccc000c00c30300cc0c0c
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cb332c3c8cf23f07fc10304cc1f307032
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3b0ce0f3b3cec03830e3fcbff2003b30e
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccc30f3c3c33300ccc33f0ccf33
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 8479681257
noncomputable def c283tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0043001fc0043c010f030fc0c000c00c3003033fc0c
noncomputable def c283tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf04fcc1ff30433c100304f0c133c07cf01ffc07f0c1
noncomputable def c283tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c283tlll c283tllr
noncomputable def c283tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cbcc3233ccbcf32300cbc0320ff04ffc1fff04cc32
noncomputable def c283tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff2c0fcbc3f203fcbfcf2fc3c83cf23f3c803f2
noncomputable def c283tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c283tlrl c283tlrr
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c283tll c283tlr
noncomputable def c283trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303380c0ef303bcf0efffc8000ef3fc83ff23ffcbc00e
noncomputable def c283trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfce0cf38f3cefcf38c3ce3333bccce00f3bc3ce
noncomputable def c283trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c283trll c283trlr
noncomputable def c283trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccff0333f0cffc33fff380033f3f383fce3ff38f033
noncomputable def c283trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f03c3c3f0f3fc3cff33fcccc0f330fccfff33
noncomputable def c283trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c283trrl c283trrr
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 6 3 2 0xfcf0fc300), c283t⟩
theorem c283tlll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlll.values = true := by
  decide +kernel
theorem c283tllr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllr.values = true := by
  decide +kernel
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c283tlll c283tllr (by decide +kernel) c283tlll_closed c283tllr_closed
theorem c283tlrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrl.values = true := by
  decide +kernel
theorem c283tlrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrr.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c283tlrl c283tlrr (by decide +kernel) c283tlrl_closed c283tlrr_closed
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trll.values = true := by
  decide +kernel
theorem c283trlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlr.values = true := by
  decide +kernel
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c283trll c283trlr (by decide +kernel) c283trll_closed c283trlr_closed
theorem c283trrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrl.values = true := by
  decide +kernel
theorem c283trrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrr.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c283trrl c283trrr (by decide +kernel) c283trrl_closed c283trrr_closed
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 8479681277
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f01fc040c1f030c0100c000c3033c01
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2c0c83323f07fc100cb332
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3b30ec3383ce003b00ecfc8ff2ffc830e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff330c3cf0ff0cc333ff3803330ccf33
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 8479681297
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25e001e50400780009294bde00025076f780009410528db629b294a36d8a6c0000000060000036d8a240028db629b00000003201
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x990007836000800014392f9000081edbe400020780f90000382001203b656414d80ed959a53603b6565ef90000382
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2866756483393) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49db6c3fdbde001db280001db648300000029e4c00780076ca000003b6cf809780edb3ea6de03b6cf92f780076ca
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x294a1db6de3a53603c1f2c00a1db6de3052876db78c00480f07cba53676db0fc09780107cba6de0041f2c14d80f07cb
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89554381887) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867159136310) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 12 3 5 0xa5360a6e94a029400294dbf6f7a5ef025e003c0048000), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2866756483393) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89554381887) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867159136310) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 8479681337
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc07c0c00c000c3030c01
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf2f3cb032f304fc1ff07332
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcec3383cecf3830effc800ec03b30e
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccc30f3c3c33300ccc33f0ccf33
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 8479681357
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd79ce0800069af3820000739ce0811a00003828c680000e080003ce73820262001e9240088000a294c6200029240000003201000000006000003f1ab2400018d5880400480efa61
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9880128d3001203ca34c000000a8930008fc69b680001df8483001277e351c09880efc460022001df4809a000793e00018d35e4931a000091e000003bf11931880077d2
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f8d1df8d35e03bf1a6b5e779ce739c0038000), (unpackWindows 5 3 5 0x2631026200440048000), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 8479681377
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304f01fc040c1f030c0100c000c3033c01
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf2f3c83f2ccc80f2ff04032c0cb0f2
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff3b0ce0f3b3cef03830e003b00e303b30e
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 8479681397
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f01fc040c1f030c0100c000c3033c01
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbcf2cfc8ff2cccb0f23f07fc1c0c8cf2
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfceff38033c3383cec03830ecc3b3ce
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0cccf33fcccc0f
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 8479681457
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc07c3c00c003c30f0c01
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf2f3cb032f304fc1ff07332
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcec3383cecf3830effc800ec03b30e
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccc30f3c3c33300ccc33f0ccf33
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 8479681477
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304f01fc040c1f0f0c0100c003c30f3c01
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2cfcbf32c3c8cf2f0cb332ff0703230c8f32
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf3b0ce333bcce0c3b30effc800ec0380ce
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff330c3cf0ff0cc333ff3803330ccf33
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 8479681497
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc07c3c00c003c30f0c01
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf2f3cb032f304fc1ff07332
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcec3383cecf3830effc800ec03b30e
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccc30f3c3c33300ccc33f0ccf33
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 8479681537
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f03f000c00f000f00fc
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83c13f07fc10304cc1f004f01fc07cc1
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3383ce0c3b30e033bff2003b3f233cbcf23fcb00e
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf33fccc30f30cfc333f3bfce00cc333
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 8479681557
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1318ddfaa490262fd7e9253188000a490262001e9253189dfaa490001ae648040088000a29000000006000003f5cca40000000c804008bf5ca31
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x262fbbf51809a3f5f93e000003bf51809880efd460008000143931a000091e0013afbe9a411a00003828c680000e0809a000793e
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208941161) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11a5dfaff24c6877ea5fa31a00efbea8c68fbbefa811a1dfaff24c6377ddf48008bf5f7d20022001df4931880077d24c6277ddf480023f5c666
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13afca34c09880128d3001203ca34c098bf528d30001ae3224c0049dfae47000077e920c0007dfa4830000002a24c004ddfae47
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312747923838) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 113179974) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfd7dfae5dfa3bf577dcefbebef7dde03bc0038000), (unpackWindows 5 3 5 0x2631026200440048000), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208941161) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312747923838) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 113179974) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 8479681577
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304f01fc040c1f0f0c0100c003c30f3c01
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf20fcb3f203cb0f2ff07032ccc8cf2
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383cecc380ce003b00e0c3b0ce
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff330c3cf0ff0cc333ff3803330ccf33
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 9759729217
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25f8d46924007e356a294bde00029240978007a490001ab0c804000371ab250000000060000063561800000000c8040078000a29
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b70f92fa000091e0268001e4d809a63519367be80000e08002000050e001203b6984004ea2da6103e80000e08002635650e
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303446137417) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7be9d6e3ba92f7b71d6d203e8dc6a369efa1db8eea001e001db492f780076d20001a8b70f8097e3adc3e4be8dc6a518007e3516d2
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x97e3527d3025e0049f4c00480f27d30013a8c9f4c0049db8d3f000116e120c000000a7930001ab29e4c004f5b8d3f
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31163523) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40668945470) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdc75b8d75b83b718d5b1a8e3add45a03b40038000), (unpackWindows 5 3 5 0x25ef025e003c0048000), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303446137417) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31163523) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40668945470) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 9759809217
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25e001e92400480eda61001f8d5e8a40f7b71aa414bde0002924000371a2010000dc6ae9400000032010000000060000063571800001ab8c8040078000a29
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9a0007936000003b70f8002635750e0000dc75a492fa000091e0001d69ce0800063ad3827be80000e080001ce73820000d39ce08002000050e
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67108864898) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21db8eea7be876e3ba80f7b71d6d24bdedc75b480fa371a85e001e001db480f780076d2025e03b70f8007e3adc3e025f8eb70f92f780076d2
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9780127d3001203c9f4c00075b8d3f0013d6e34fc007e3507d30001aba9e4c0001db8d3f7be9d6e3ba80001db848300000029e4c0049db8d3f
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 660311786) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2014239806) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6e3adc6badc1db8c6af8eb4076f5a769ce739c0038000), (unpackWindows 6 3 5 0x12f781ef025e003c0048000), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67108864898) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 660311786) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2014239806) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21279681237
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x311000efb2900000000032010001100000b290631801dfaf740001801dfaf740031801dfaf74c631801dfaf740631e000efae8c63183bf5dc440031e000efae8003183bf5dc440000000000180000003bf5dc24000183bf5dc44063183bf5dc44c631e000efae8
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x40000050e4c636000003828c63600000382c631801df56790031801df56790631801df5679002360000038200009000efb690623100007b49c623100007b49c463100000b49c6311000efb290263100000b490013100007b490001801df5679
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 108924666575657) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1dfa48302631000077dac4631000077dac630c000ef5560030c000ef5560630c000ef55600011000077da06231000efd4600000000efd4600131000efd46062360000793ec46360000091e001360000793ec62360000793ec6231000efd46
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xc6311000f28db00311000f28db06311000f28dbc6231000128db00131000128db06231000128db00009000f28db0631101dfaec70000901dfaec70031101dfaec70631801dea8b30001801dea8b30031801dea8b3c631801dea8b3c631101dfaec7
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43155) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42013370091806) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x1dfa000ef0000700000), (unpackWindows 15 4 5 0xc6318063180031800018c63110631100311c623106231c46310263100131000110000900000), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 3) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 3) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 3) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 108924666575657) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 3) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 3) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 3) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43155) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 3) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42013370091806) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21279681277
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c013c07f013333ccc00c00f00330c01
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f233cbcf2ff07032f3043c13f07332
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3b0ce0f3b3ce0c3b30effc800ec0380ce
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccc33f3cfc33300ccc33f0ccf33
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 21279681297
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2510001d4490002401cf51a400113da8542900044000050a400113da75429251440000512400000000c40100001a743100400003da758240000000000c0000003da7430000000f6a1358000006a134401
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x94401cf691800113d73da4600950000748f800000073da460004401cf691800043da74a0e25150000048791454000007020114573da51e4045400000702000100000283800043da84a36
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4746424783993) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4541cf69e860115173da7a1804541cf69e764515001cf5da914543d73d76a0115173da79d894511cf5cf520114573d73d4894510001cf520004400073d4804510001cf520114473d73d4894515cf5cf52
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6073da85dc00185cf6a177009440012454c00090074915300044f69e454c00091cf69d470000173da751c00006a12911300000000a444c000069d291130000073da751c00095cf69d47
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 485918979) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2547946609222) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x3da84f69d5cf6873da5cf5c73d73d73c01cf0001c0000), (unpackWindows 6 3 6 0x251440451009440011000240000), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4746424783993) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 485918979) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2547946609222) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21279681337
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333ccc3c33f0c0330c0cf0300f000c0330003030c
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83c13f07fc10304cc1f004f01fc07cc1
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3383ce0c3b30e033bff2003b3f233cbcf23fcb00e
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcf33fccc33f30cfc333f3bfce00cc333
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 21279681357
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd79ce080006daf3820000739ce0811a00003828c680000e080003ce73820262001e9240088000a294c6200029240000003201000000006000003f1bb2400018dd880400480efa61
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9880128d3001203ca34c000000a8930008fc6db680001df8483001277e371c09880efc460022001df4809a000793e00018db5e4931a000091e000003bf11931880077d2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f8d9df8db5e03bf1b6b5e779ce739c0038000), (unpackWindows 5 3 5 0x2631026200440048000), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 21279681377
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc13c07f010307ccc30040cc00c00f03333c01
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fcb33203cb0323f07fc10ccb0f2
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcec3383cecf38f0efc3830e003b00ecc380ce
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3ccff3330cfc330ccc03f
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21279681397
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c013c07f013333ccc00c00f00330c01
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f233cbcf2ff07032f3043c13f07332
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3b0ce0f3b3ce0c3b30effc800ec0380ce
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccc33f3cfc33300ccc33f0ccf33
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21279681477
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc13c07f010307cfc30040fc00c00f033f3c01
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2003bcf2cfc8ff2cccb0f23f07fc1c0c8cf2
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcec3383cecf38f0efc3830e303bc0ecc380ce
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3ccff3330cfc330ccc03f
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 21279681497
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc13307c013c07f0133f3cfc00c00f003f0c01
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3cb3f2c0cb3320f04fc1ff070f2
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff383cecf38fcecc380ce003b00e0c3b0ce
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ccff3330cfc330cccc3f
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 21279681537
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f0043fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cbfc1c0cb332f3043c1fc040c13304fc1
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf3b30e033b0ce003b00ecfc8ff2ffc830e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 21279681557
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x262001e92400480efa690022fd768a4008bf5da314c6200029240006ba32010001aee48040003f5dca4000000006000003f5d1800000000c8040088000a29
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9880efd460022fbbf51809a000793e000003bf51800880efd46000800014380023f5d50e046377ea9e411a00003828c680000e0931a000091e
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75327580793) c308tll c308tlr
noncomputable def c308trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x231a3eefbea046877ebdd9318ddf77d20008fd7599a31a00efbea046277ddf493189df77d20022001df4811880077d24c62001df48118ddf77d2
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x480f28d30022fd7a34c0005dfaec7001377ebb1c09880128d30001aeb224c0001dfaec7000077e920c000000a8930001aeaa24c0049dfaec7
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75797344118) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41002401094) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3f5dbbf477eaefb9df77dde03bc0038000), (unpackWindows 6 3 5 0x13188231026200440048000), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75327580793) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trl.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75797344118) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41002401094) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 21279681577
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c013c07f0133f3cfc00c00f003f0c01
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f233cbcf2ff07032f3043c13f07332
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf380cec3383cec03830e3fcbff2003b30e
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 22559809217
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1efbb75da41025ef00000a490000f6ebb9a2900000bb75dcbd001ef3b75da4100000d7723201000003b75dca50000000000180000006ebb918000000000032010000f00000a29
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xedd3e0012f000edd3e000046ebb950e025f40000091e0013400007936001f4000003824bdf40000038200009000eda6903def01dbaa7903def6ddbaa79000040000050e
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1301375121993) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7bdf4bb6edbea03df401dbaf76001f4bb75d8667bdf4000edbea7bdf43b6edbea03def01db76d203def6ddb76d2001efbb6edd3e0000f000076d2025ef000076d2001f43b75d866
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1efbb75e7d30012f000127d300009000f27d3001ef3b75e7d30000901dbaebf0000f6ddbaebf0000001dba483000000000a79300000d772a7930000f6ebb07d3
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68120024428406) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2127005932862) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xbb75d3b75d6ddba01dba6ebb96ddb701db7bb6ed3b6ed000ed0000700000), (unpackWindows 7 4 5 0x3def025ef001ef0012f0000f0000900000), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 3) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 3) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 3) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1301375121993) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 3) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 3) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 3) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68120024428406) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 3) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2127005932862) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 799889377
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c800e00cc0c100c0c0c3007c0d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 8479905217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e00cccf3f03703200c0c01030400e
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 14879905217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x337ccdf034f0dfc34f010304f3000c0c303004c0d
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc03f00cc0f333ccc0e0c3b0f20ccb3320038f0e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 799969377
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0307c3dfcf4c0100c0ccc3f30f01
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c3803333cf3f2c0cb332c3c800e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 8479985217
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccbcfdfff70320307c3d00c0c013c07f3d
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00cccf33fccccecfc800e0c38fce
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 14879985217
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307c010304cc13fc3ff000c0cf0f3c0c01
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xefff70320fc83fdff07c3d33f4ffd
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333f3bfce00cc3cec338ccef33b3ce
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0fcc33f3cfccf30cccf33fccfcf3
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 861825457
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334f01030403c00c0c303cc0c01
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00e0c38f023008302cc0b0c2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 861905457
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3004f010304f3000c0c300cc003c
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0800e0c3b0c2300b3023c083c2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 862609377
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc800e0c380320334ccd3f34c32
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116
