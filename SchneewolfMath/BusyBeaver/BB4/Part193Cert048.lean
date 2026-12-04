import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5157M : Machine 4 := unpackMachine4 14273783497
noncomputable def c5157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c5157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3f23fcbff203cb0f23337ccdc0c83f2
noncomputable def c5157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5157tl c5157tr
noncomputable def c5157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5157t⟩
theorem c5157tl_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157tl.values = true := by
  decide +kernel
theorem c5157tr_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157tr.values = true := by
  decide +kernel
theorem c5157t_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5157tl c5157tr (by decide +kernel) c5157tl_closed c5157tr_closed
noncomputable def c5157 : VerifiedNonhalting4 := ⟨c5157M,
  GhostNGram.check_neverHalts c5157M c5157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5157t_closed)⟩
noncomputable def c5158M : Machine 4 := unpackMachine4 14913783497
noncomputable def c5158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5158tl c5158tr
noncomputable def c5158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5158t⟩
theorem c5158tl_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158tl.values = true := by
  decide +kernel
theorem c5158tr_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158tr.values = true := by
  decide +kernel
theorem c5158t_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5158tl c5158tr (by decide +kernel) c5158tl_closed c5158tr_closed
noncomputable def c5158 : VerifiedNonhalting4 := ⟨c5158M,
  GhostNGram.check_neverHalts c5158M c5158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5158t_closed)⟩
noncomputable def c5159M : Machine 4 := unpackMachine4 14084991497
noncomputable def c5159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03bc3f3fc83f2cfcbff233340f1c3c4cfc00c3c30f3f3ccd
noncomputable def c5159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5159t⟩
theorem c5159t_closed : every (GhostNGram.checkLocal c5159M c5159S 1) c5159t.values = true := by
  decide +kernel
noncomputable def c5159 : VerifiedNonhalting4 := ⟨c5159M,
  GhostNGram.check_neverHalts c5159M c5159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5159t_closed)⟩
noncomputable def c5160M : Machine 4 := unpackMachine4 14091391497
noncomputable def c5160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c30f0c3cfc
noncomputable def c5160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc800ec03b3f2f3340320fc8ff2
noncomputable def c5160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5160tl c5160tr
noncomputable def c5160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5160t⟩
theorem c5160tl_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160tl.values = true := by
  decide +kernel
theorem c5160tr_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160tr.values = true := by
  decide +kernel
theorem c5160t_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5160tl c5160tr (by decide +kernel) c5160tl_closed c5160tr_closed
noncomputable def c5160 : VerifiedNonhalting4 := ⟨c5160M,
  GhostNGram.check_neverHalts c5160M c5160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5160t_closed)⟩
noncomputable def c5161M : Machine 4 := unpackMachine4 14100991497
noncomputable def c5161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03bc3ff3343f200380f10337c3000c0c3033f0ccd
noncomputable def c5161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5161t⟩
theorem c5161t_closed : every (GhostNGram.checkLocal c5161M c5161S 1) c5161t.values = true := by
  decide +kernel
noncomputable def c5161 : VerifiedNonhalting4 := ⟨c5161M,
  GhostNGram.check_neverHalts c5161M c5161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5161t_closed)⟩
noncomputable def c5162M : Machine 4 := unpackMachine4 14107391497
noncomputable def c5162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ef0fcc32f0c83f203c4ccd00c3c3033f3ccd
noncomputable def c5162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5162t⟩
theorem c5162t_closed : every (GhostNGram.checkLocal c5162M c5162S 1) c5162t.values = true := by
  decide +kernel
noncomputable def c5162 : VerifiedNonhalting4 := ⟨c5162M,
  GhostNGram.check_neverHalts c5162M c5162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5162t_closed)⟩
noncomputable def c5163M : Machine 4 := unpackMachine4 14116991497
noncomputable def c5163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c30f0c3cfc
noncomputable def c5163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03ec0f8ff2f3343f2cfcbff2
noncomputable def c5163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5163tl c5163tr
noncomputable def c5163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5163t⟩
theorem c5163tl_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163tl.values = true := by
  decide +kernel
theorem c5163tr_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163tr.values = true := by
  decide +kernel
theorem c5163t_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5163tl c5163tr (by decide +kernel) c5163tl_closed c5163tr_closed
noncomputable def c5163 : VerifiedNonhalting4 := ⟨c5163M,
  GhostNGram.check_neverHalts c5163M c5163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5163t_closed)⟩
noncomputable def c5164M : Machine 4 := unpackMachine4 14120191497
noncomputable def c5164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c4c0d33f3cfc00c0c30f0c0c31
noncomputable def c5164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef0fc03ec0f80fecfc8ff2f3370320fcbff2
noncomputable def c5164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5164tl c5164tr
noncomputable def c5164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5164t⟩
theorem c5164tl_closed : every (GhostNGram.checkLocal c5164M c5164S 1) c5164tl.values = true := by
  decide +kernel
theorem c5164tr_closed : every (GhostNGram.checkLocal c5164M c5164S 1) c5164tr.values = true := by
  decide +kernel
theorem c5164t_closed : every (GhostNGram.checkLocal c5164M c5164S 1) c5164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5164tl c5164tr (by decide +kernel) c5164tl_closed c5164tr_closed
noncomputable def c5164 : VerifiedNonhalting4 := ⟨c5164M,
  GhostNGram.check_neverHalts c5164M c5164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5164t_closed)⟩
noncomputable def c5165M : Machine 4 := unpackMachine4 14123391497
noncomputable def c5165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fffcb03ecfc8c320fc8ff233340f1c3c4cfc00c3c30f3f3ccd
noncomputable def c5165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5165t⟩
theorem c5165t_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165t.values = true := by
  decide +kernel
noncomputable def c5165 : VerifiedNonhalting4 := ⟨c5165M,
  GhostNGram.check_neverHalts c5165M c5165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5165t_closed)⟩
noncomputable def c5166M : Machine 4 := unpackMachine4 14136191497
noncomputable def c5166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bef58d5f12efbd6357c43bee98d5f12efba6357c4000f58d5f10efb80097c4bbee0025f12efb800018000000000600ef58000180000e000de50003a6357c4
noncomputable def c5166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de0026385f7780098e17dde98b7174077d62dc5d7ddf58b717400056358c97dde000f1740778003c2d000098b6474000562d91d000098d6324077a62dc5d
noncomputable def c5166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c5166tll c5166tlr
noncomputable def c5166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x251ac6ad8efc46b1ab6002404c6ad8efc0131ab6bbf004c6ad800046b13823bf00001239f77d6358e17dde98d6384077d6358e100000194e0aefc000048e
noncomputable def c5166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1df1ac6f5df77c6b1bd77dde0002e9c0778131bd77dde04c6f5cefbc6b16bebbef1ac5afaefb81316be000e04c5af8efb81316be000f1ac5af8077800058f
noncomputable def c5166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228815792822) c5166trl c5166trr
noncomputable def c5166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32118102241) c5166tl c5166tr
noncomputable def c5166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d531ac6b1026200240018000), (unpackWindows 6 3 5 0x2efb9df77dde03bc0038000), c5166t⟩
theorem c5166tll_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166tll.values = true := by
  decide +kernel
theorem c5166tlr_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166tlr.values = true := by
  decide +kernel
theorem c5166tl_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c5166tll c5166tlr (by decide +kernel) c5166tll_closed c5166tlr_closed
theorem c5166trl_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166trl.values = true := by
  decide +kernel
theorem c5166trr_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166trr.values = true := by
  decide +kernel
theorem c5166tr_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228815792822) c5166trl c5166trr (by decide +kernel) c5166trl_closed c5166trr_closed
theorem c5166t_closed : every (GhostNGram.checkLocal c5166M c5166S 2) c5166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32118102241) c5166tl c5166tr (by decide +kernel) c5166tl_closed c5166tr_closed
noncomputable def c5166 : VerifiedNonhalting4 := ⟨c5166M,
  GhostNGram.check_neverHalts c5166M c5166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5166t_closed)⟩
noncomputable def c5167M : Machine 4 := unpackMachine4 14081799497
noncomputable def c5167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c30f0c3cfc
noncomputable def c5167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03fc0fcff2f3343f2cfcbff2
noncomputable def c5167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5167tl c5167tr
noncomputable def c5167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5167t⟩
theorem c5167tl_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167tl.values = true := by
  decide +kernel
theorem c5167tr_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167tr.values = true := by
  decide +kernel
theorem c5167t_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5167tl c5167tr (by decide +kernel) c5167tl_closed c5167tr_closed
noncomputable def c5167 : VerifiedNonhalting4 := ⟨c5167M,
  GhostNGram.check_neverHalts c5167M c5167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5167t_closed)⟩
noncomputable def c5168M : Machine 4 := unpackMachine4 14209815497
noncomputable def c5168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf3cf0ffc3c3c0cc0f3000c0c30f0c3f30
noncomputable def c5168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c73f1fff303133f3cfc3ff3331
noncomputable def c5168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5168tll c5168tlr
noncomputable def c5168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbfcd33cbcf2f3373cd03370cd3334fcd
noncomputable def c5168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfff30cfc3f00ff03330ffc3
noncomputable def c5168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5168trl c5168trr
noncomputable def c5168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c5168tl c5168tr
noncomputable def c5168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5168t⟩
theorem c5168tll_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168tll.values = true := by
  decide +kernel
theorem c5168tlr_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168tlr.values = true := by
  decide +kernel
theorem c5168tl_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5168tll c5168tlr (by decide +kernel) c5168tll_closed c5168tlr_closed
theorem c5168trl_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168trl.values = true := by
  decide +kernel
theorem c5168trr_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168trr.values = true := by
  decide +kernel
theorem c5168tr_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5168trl c5168trr (by decide +kernel) c5168trl_closed c5168trr_closed
theorem c5168t_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c5168tl c5168tr (by decide +kernel) c5168tl_closed c5168tr_closed
noncomputable def c5168 : VerifiedNonhalting4 := ⟨c5168M,
  GhostNGram.check_neverHalts c5168M c5168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5168t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
