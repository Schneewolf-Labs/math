import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4200M : Machine 4 := unpackMachine4 2235843257
noncomputable def c4200tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28b78003c21dee801e2570000000320101de000f08407a007895c00000000600ef400001805bd00000600fba007895c
noncomputable def c4200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01e2ef8fba0f178aedee83c5e2b80000f1789edd24000d984000006438200018bc4e0807a0f178ae
noncomputable def c4200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1050387953249) c4200tll c4200tlr
noncomputable def c4200trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef78bc774807de2f1dd23ef78bc774b7ba006c5cadd1601e2ef807a006c5ca3ee801b1728003e2f1dd2
noncomputable def c4200trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef63c5e91c07d8f17a473ef63c5e91f74580037b3a2de000103c00380037933d16000decc0038f17a47
noncomputable def c4200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038031) c4200trl c4200trr
noncomputable def c4200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1049448909758) c4200tl c4200tr
noncomputable def c4200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c5c0018000), (unpackWindows 12 3 5 0xdef67dec07def743ee803d28b780efdd167a2c0038000), c4200t⟩
theorem c4200tll_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200tll.values = true := by
  decide +kernel
theorem c4200tlr_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200tlr.values = true := by
  decide +kernel
theorem c4200tl_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1050387953249) c4200tll c4200tlr (by decide +kernel) c4200tll_closed c4200tlr_closed
theorem c4200trl_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200trl.values = true := by
  decide +kernel
theorem c4200trr_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200trr.values = true := by
  decide +kernel
theorem c4200tr_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038031) c4200trl c4200trr (by decide +kernel) c4200trl_closed c4200trr_closed
theorem c4200t_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1049448909758) c4200tl c4200tr (by decide +kernel) c4200tl_closed c4200tr_closed
noncomputable def c4200 : VerifiedNonhalting4 := ⟨c4200M,
  GhostNGram.check_neverHalts c4200M c4200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4200t_closed)⟩
noncomputable def c4201M : Machine 4 := unpackMachine4 2235843457
noncomputable def c4201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf3cff0300f3ccf0000c3c030f03c3c3f0
noncomputable def c4201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0733c13cf04f0c1cc00400c1cc3073cc1
noncomputable def c4201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c4201tll c4201tlr
noncomputable def c4201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c33e0ccf803f200cc830f20f3c8c03e
noncomputable def c4201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff0f0c33cf00f033f830f30f3ccf30f
noncomputable def c4201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c4201trl c4201trr
noncomputable def c4201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c4201tl c4201tr
noncomputable def c4201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c4201t⟩
theorem c4201tll_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201tll.values = true := by
  decide +kernel
theorem c4201tlr_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201tlr.values = true := by
  decide +kernel
theorem c4201tl_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c4201tll c4201tlr (by decide +kernel) c4201tll_closed c4201tlr_closed
theorem c4201trl_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201trl.values = true := by
  decide +kernel
theorem c4201trr_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201trr.values = true := by
  decide +kernel
theorem c4201tr_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c4201trl c4201trr (by decide +kernel) c4201trl_closed c4201trr_closed
theorem c4201t_closed : every (GhostNGram.checkLocal c4201M c4201S 2) c4201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c4201tl c4201tr (by decide +kernel) c4201tl_closed c4201tr_closed
noncomputable def c4201 : VerifiedNonhalting4 := ⟨c4201M,
  GhostNGram.check_neverHalts c4201M c4201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4201t_closed)⟩
noncomputable def c4202M : Machine 4 := unpackMachine4 2239043257
noncomputable def c4202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c333e0c3ccf00f00304f0c1000c3c03000c300332
noncomputable def c4202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4202t⟩
theorem c4202t_closed : every (GhostNGram.checkLocal c4202M c4202S 2) c4202t.values = true := by
  decide +kernel
noncomputable def c4202 : VerifiedNonhalting4 := ⟨c4202M,
  GhostNGram.check_neverHalts c4202M c4202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4202t_closed)⟩
noncomputable def c4203M : Machine 4 := unpackMachine4 2239043337
noncomputable def c4203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c00307cff0f33c3c3f000c33c330f3cc00c30000c3c030f30c3c0f0
noncomputable def c4203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0f0333cfc0f0f3ccf00f3cc3c333e0fcf8ffc13f304f3c100cc830f3
noncomputable def c4203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c4203tl c4203tr
noncomputable def c4203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4203t⟩
theorem c4203tl_closed : every (GhostNGram.checkLocal c4203M c4203S 2) c4203tl.values = true := by
  decide +kernel
theorem c4203tr_closed : every (GhostNGram.checkLocal c4203M c4203S 2) c4203tr.values = true := by
  decide +kernel
theorem c4203t_closed : every (GhostNGram.checkLocal c4203M c4203S 2) c4203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c4203tl c4203tr (by decide +kernel) c4203tl_closed c4203tr_closed
noncomputable def c4203 : VerifiedNonhalting4 := ⟨c4203M,
  GhostNGram.check_neverHalts c4203M c4203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4203t_closed)⟩
noncomputable def c4204M : Machine 4 := unpackMachine4 2239043457
noncomputable def c4204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c10cf040f3c0030430c130fc0cff0000c3c030303c0033c
noncomputable def c4204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cf00f0cc3c3f0f03cf830f300cc8033e0ccf80cf3
noncomputable def c4204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c4204tl c4204tr
noncomputable def c4204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c4204t⟩
theorem c4204tl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tl.values = true := by
  decide +kernel
theorem c4204tr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tr.values = true := by
  decide +kernel
theorem c4204t_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c4204tl c4204tr (by decide +kernel) c4204tl_closed c4204tr_closed
noncomputable def c4204 : VerifiedNonhalting4 := ⟨c4204M,
  GhostNGram.check_neverHalts c4204M c4204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4204t_closed)⟩
noncomputable def c4205M : Machine 4 := unpackMachine4 3458243217
noncomputable def c4205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccbc3333ccc3200c30010307c32
noncomputable def c4205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4205t⟩
theorem c4205t_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205t.values = true := by
  decide +kernel
noncomputable def c4205 : VerifiedNonhalting4 := ⟨c4205M,
  GhostNGram.check_neverHalts c4205M c4205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4205t_closed)⟩
noncomputable def c4206M : Machine 4 := unpackMachine4 4738243217
noncomputable def c4206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f03fc33fcc8c3333cc332cccb0c100c00c1c0c8f32
noncomputable def c4206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4206t⟩
theorem c4206t_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206t.values = true := by
  decide +kernel
noncomputable def c4206 : VerifiedNonhalting4 := ⟨c4206M,
  GhostNGram.check_neverHalts c4206M c4206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4206t_closed)⟩
noncomputable def c4207M : Machine 4 := unpackMachine4 8597443237
noncomputable def c4207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3c3320c38cf330300c100c3030ccc0cc1
noncomputable def c4207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4207t⟩
theorem c4207t_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207t.values = true := by
  decide +kernel
noncomputable def c4207 : VerifiedNonhalting4 := ⟨c4207M,
  GhostNGram.check_neverHalts c4207M c4207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4207t_closed)⟩
noncomputable def c4208M : Machine 4 := unpackMachine4 8607043237
noncomputable def c4208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc830e0304cc1f30400c303033000c3030ccc3c0c
noncomputable def c4208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303cf33fcccc33fc38033f0cccf3
noncomputable def c4208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c4208tl c4208tr
noncomputable def c4208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4208t⟩
theorem c4208tl_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tl.values = true := by
  decide +kernel
theorem c4208tr_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tr.values = true := by
  decide +kernel
theorem c4208t_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c4208tl c4208tr (by decide +kernel) c4208tl_closed c4208tr_closed
noncomputable def c4208 : VerifiedNonhalting4 := ⟨c4208M,
  GhostNGram.check_neverHalts c4208M c4208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4208t_closed)⟩
noncomputable def c4209M : Machine 4 := unpackMachine4 8629443237
noncomputable def c4209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0c3c300c103c30f000c3030ccc33f0
noncomputable def c4209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf33f043320cf8ff3
noncomputable def c4209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4209tl c4209tr
noncomputable def c4209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4209t⟩
theorem c4209tl_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209tl.values = true := by
  decide +kernel
theorem c4209tr_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209tr.values = true := by
  decide +kernel
theorem c4209t_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4209tl c4209tr (by decide +kernel) c4209tl_closed c4209tr_closed
noncomputable def c4209 : VerifiedNonhalting4 := ⟨c4209M,
  GhostNGram.check_neverHalts c4209M c4209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4209t_closed)⟩
noncomputable def c4210M : Machine 4 := unpackMachine4 8632643237
noncomputable def c4210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3c3320cf8cf330300c100c3030ccc0cc1
noncomputable def c4210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4210t⟩
theorem c4210t_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210t.values = true := by
  decide +kernel
noncomputable def c4210 : VerifiedNonhalting4 := ⟨c4210M,
  GhostNGram.check_neverHalts c4210M c4210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4210t_closed)⟩
noncomputable def c4211M : Machine 4 := unpackMachine4 8639043237
noncomputable def c4211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3ccf30cf80f3303ccc130300c1ccc0030c0c03300030332
noncomputable def c4211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4211t⟩
theorem c4211t_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211t.values = true := by
  decide +kernel
noncomputable def c4211 : VerifiedNonhalting4 := ⟨c4211M,
  GhostNGram.check_neverHalts c4211M c4211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4211t_closed)⟩
noncomputable def c4212M : Machine 4 := unpackMachine4 8578243337
noncomputable def c4212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf3303003000300c1
noncomputable def c4212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4212t⟩
theorem c4212t_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212t.values = true := by
  decide +kernel
noncomputable def c4212 : VerifiedNonhalting4 := ⟨c4212M,
  GhostNGram.check_neverHalts c4212M c4212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4212t_closed)⟩
noncomputable def c4213M : Machine 4 := unpackMachine4 8578251357
noncomputable def c4213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf30304030303000d
noncomputable def c4213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4213t⟩
theorem c4213t_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213t.values = true := by
  decide +kernel
noncomputable def c4213 : VerifiedNonhalting4 := ⟨c4213M,
  GhostNGram.check_neverHalts c4213M c4213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4213t_closed)⟩
noncomputable def c4214M : Machine 4 := unpackMachine4 8578259357
noncomputable def c4214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1003400100c0c0cf033001
noncomputable def c4214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cc33200c8c32f0c8c33
noncomputable def c4214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4214tl c4214tr
noncomputable def c4214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4214t⟩
theorem c4214tl_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214tl.values = true := by
  decide +kernel
theorem c4214tr_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214tr.values = true := by
  decide +kernel
theorem c4214t_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4214tl c4214tr (by decide +kernel) c4214tl_closed c4214tr_closed
noncomputable def c4214 : VerifiedNonhalting4 := ⟨c4214M,
  GhostNGram.check_neverHalts c4214M c4214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4214t_closed)⟩
noncomputable def c4215M : Machine 4 := unpackMachine4 8578267357
noncomputable def c4215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d03070c100c0c0cf03000d
noncomputable def c4215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c4215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4215tl c4215tr
noncomputable def c4215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4215t⟩
theorem c4215tl_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tl.values = true := by
  decide +kernel
theorem c4215tr_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tr.values = true := by
  decide +kernel
theorem c4215t_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4215tl c4215tr (by decide +kernel) c4215tl_closed c4215tr_closed
noncomputable def c4215 : VerifiedNonhalting4 := ⟨c4215M,
  GhostNGram.check_neverHalts c4215M c4215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4215t_closed)⟩
noncomputable def c4216M : Machine 4 := unpackMachine4 8578275357
noncomputable def c4216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb00d3037c0d03070c100c0c0cf03000d
noncomputable def c4216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cf0333ccbf3200ccc33
noncomputable def c4216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4216tl c4216tr
noncomputable def c4216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4216t⟩
theorem c4216tl_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tl.values = true := by
  decide +kernel
theorem c4216tr_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tr.values = true := by
  decide +kernel
theorem c4216t_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4216tl c4216tr (by decide +kernel) c4216tl_closed c4216tr_closed
noncomputable def c4216 : VerifiedNonhalting4 := ⟨c4216M,
  GhostNGram.check_neverHalts c4216M c4216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4216t_closed)⟩
noncomputable def c4217M : Machine 4 := unpackMachine4 8578291357
noncomputable def c4217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf30304030303000d
noncomputable def c4217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4217t⟩
theorem c4217t_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217t.values = true := by
  decide +kernel
noncomputable def c4217 : VerifiedNonhalting4 := ⟨c4217M,
  GhostNGram.check_neverHalts c4217M c4217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4217t_closed)⟩
noncomputable def c4218M : Machine 4 := unpackMachine4 8578299357
noncomputable def c4218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f30cc0320ccbc3330340c10037c0c00c0c0c0007c0d
noncomputable def c4218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4218t⟩
theorem c4218t_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218t.values = true := by
  decide +kernel
noncomputable def c4218 : VerifiedNonhalting4 := ⟨c4218M,
  GhostNGram.check_neverHalts c4218M c4218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4218t_closed)⟩
noncomputable def c4219M : Machine 4 := unpackMachine4 8578307357
noncomputable def c4219t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f33c03c30333c0cff033000340032000c0300c003040332
noncomputable def c4219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4219t⟩
theorem c4219t_closed : every (GhostNGram.checkLocal c4219M c4219S 2) c4219t.values = true := by
  decide +kernel
noncomputable def c4219 : VerifiedNonhalting4 := ⟨c4219M,
  GhostNGram.check_neverHalts c4219M c4219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4219t_closed)⟩
noncomputable def c4220M : Machine 4 := unpackMachine4 8578315357
noncomputable def c4220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c4220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc330cc803330cccf3
noncomputable def c4220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4220tl c4220tr
noncomputable def c4220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4220t⟩
theorem c4220tl_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220tl.values = true := by
  decide +kernel
theorem c4220tr_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220tr.values = true := by
  decide +kernel
theorem c4220t_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4220tl c4220tr (by decide +kernel) c4220tl_closed c4220tr_closed
noncomputable def c4220 : VerifiedNonhalting4 := ⟨c4220M,
  GhostNGram.check_neverHalts c4220M c4220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4220t_closed)⟩
noncomputable def c4221M : Machine 4 := unpackMachine4 8578331357
noncomputable def c4221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f433233cc0c100c0c30303003d
noncomputable def c4221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4221t⟩
theorem c4221t_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221t.values = true := by
  decide +kernel
noncomputable def c4221 : VerifiedNonhalting4 := ⟨c4221M,
  GhostNGram.check_neverHalts c4221M c4221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4221t_closed)⟩
noncomputable def c4222M : Machine 4 := unpackMachine4 8578347357
noncomputable def c4222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03c33230cbc32f0cc03d30f7c0c00c0c0c0307c3d
noncomputable def c4222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4222t⟩
theorem c4222t_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222t.values = true := by
  decide +kernel
noncomputable def c4222 : VerifiedNonhalting4 := ⟨c4222M,
  GhostNGram.check_neverHalts c4222M c4222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4222t_closed)⟩
noncomputable def c4223M : Machine 4 := unpackMachine4 8578355357
noncomputable def c4223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0f0cc8c33f0cc03d30f7c0c00c0c0c0307c3d
noncomputable def c4223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4223t⟩
theorem c4223t_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223t.values = true := by
  decide +kernel
noncomputable def c4223 : VerifiedNonhalting4 := ⟨c4223M,
  GhostNGram.check_neverHalts c4223M c4223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4223t_closed)⟩
noncomputable def c4224M : Machine 4 := unpackMachine4 8578371357
noncomputable def c4224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f00f40c10f04c0c00c00f03c30332
noncomputable def c4224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4224t⟩
theorem c4224t_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224t.values = true := by
  decide +kernel
noncomputable def c4224 : VerifiedNonhalting4 := ⟨c4224M,
  GhostNGram.check_neverHalts c4224M c4224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4224t_closed)⟩
noncomputable def c4225M : Machine 4 := unpackMachine4 8578379357
noncomputable def c4225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf30304030303003d
noncomputable def c4225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4225t⟩
theorem c4225t_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225t.values = true := by
  decide +kernel
noncomputable def c4225 : VerifiedNonhalting4 := ⟨c4225M,
  GhostNGram.check_neverHalts c4225M c4225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4225t_closed)⟩
noncomputable def c4226M : Machine 4 := unpackMachine4 8578387357
noncomputable def c4226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f0c3cc300f3c0cc00f20c0cff033000c800c1000f4300c000c0000c000040332
noncomputable def c4226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4226t⟩
theorem c4226t_closed : every (GhostNGram.checkLocal c4226M c4226S 2) c4226t.values = true := by
  decide +kernel
noncomputable def c4226 : VerifiedNonhalting4 := ⟨c4226M,
  GhostNGram.check_neverHalts c4226M c4226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4226t_closed)⟩
noncomputable def c4227M : Machine 4 := unpackMachine4 8578395357
noncomputable def c4227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f403200f40010304c3d3c33c0c0c3000c00c03303033f0c
noncomputable def c4227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fc0f3c3c0cff3cc0f333ccf3330cfc33fcccc0f
noncomputable def c4227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4227tl c4227tr
noncomputable def c4227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4227t⟩
theorem c4227tl_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227tl.values = true := by
  decide +kernel
theorem c4227tr_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227tr.values = true := by
  decide +kernel
theorem c4227t_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4227tl c4227tr (by decide +kernel) c4227tl_closed c4227tr_closed
noncomputable def c4227 : VerifiedNonhalting4 := ⟨c4227M,
  GhostNGram.check_neverHalts c4227M c4227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4227t_closed)⟩
noncomputable def c4228M : Machine 4 := unpackMachine4 8597443377
noncomputable def c4228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0038cf303040303030332
noncomputable def c4228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4228t⟩
theorem c4228t_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228t.values = true := by
  decide +kernel
noncomputable def c4228 : VerifiedNonhalting4 := ⟨c4228M,
  GhostNGram.check_neverHalts c4228M c4228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4228t_closed)⟩
noncomputable def c4229M : Machine 4 := unpackMachine4 8600643377
noncomputable def c4229t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccf00f0c0ccf033fc0cc003200cc80001000c0300c00304000e
noncomputable def c4229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4229t⟩
theorem c4229t_closed : every (GhostNGram.checkLocal c4229M c4229S 2) c4229t.values = true := by
  decide +kernel
noncomputable def c4229 : VerifiedNonhalting4 := ⟨c4229M,
  GhostNGram.check_neverHalts c4229M c4229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4229t_closed)⟩
noncomputable def c4230M : Machine 4 := unpackMachine4 8607043377
noncomputable def c4230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380320ccbc0c00c000c30300c1
noncomputable def c4230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc33f03803330cccf3
noncomputable def c4230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4230tl c4230tr
noncomputable def c4230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4230t⟩
theorem c4230tl_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tl.values = true := by
  decide +kernel
theorem c4230tr_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tr.values = true := by
  decide +kernel
theorem c4230t_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4230tl c4230tr (by decide +kernel) c4230tl_closed c4230tr_closed
noncomputable def c4230 : VerifiedNonhalting4 := ⟨c4230M,
  GhostNGram.check_neverHalts c4230M c4230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4230t_closed)⟩
noncomputable def c4231M : Machine 4 := unpackMachine4 8629443377
noncomputable def c4231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0cc80c10f04c0c00c00f03c3003e
noncomputable def c4231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4231t⟩
theorem c4231t_closed : every (GhostNGram.checkLocal c4231M c4231S 1) c4231t.values = true := by
  decide +kernel
noncomputable def c4231 : VerifiedNonhalting4 := ⟨c4231M,
  GhostNGram.check_neverHalts c4231M c4231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4231t_closed)⟩
noncomputable def c4232M : Machine 4 := unpackMachine4 8632643377
noncomputable def c4232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f00f8cf303040303030332
noncomputable def c4232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4232t⟩
theorem c4232t_closed : every (GhostNGram.checkLocal c4232M c4232S 1) c4232t.values = true := by
  decide +kernel
noncomputable def c4232 : VerifiedNonhalting4 := ⟨c4232M,
  GhostNGram.check_neverHalts c4232M c4232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4232t_closed)⟩
noncomputable def c4233M : Machine 4 := unpackMachine4 8639043377
noncomputable def c4233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0cc80c100c803e3c33c0c0c3000c00c03303033f0c
noncomputable def c4233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff03cf0f033ccf3f3cff33f0ccf3303ccc0f
noncomputable def c4233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c4233tl c4233tr
noncomputable def c4233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4233t⟩
theorem c4233tl_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tl.values = true := by
  decide +kernel
theorem c4233tr_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tr.values = true := by
  decide +kernel
theorem c4233t_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c4233tl c4233tr (by decide +kernel) c4233tl_closed c4233tr_closed
noncomputable def c4233 : VerifiedNonhalting4 := ⟨c4233M,
  GhostNGram.check_neverHalts c4233M c4233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4233t_closed)⟩
noncomputable def c4234M : Machine 4 := unpackMachine4 8578243397
noncomputable def c4234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f33cc00f03040303030332
noncomputable def c4234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4234t⟩
theorem c4234t_closed : every (GhostNGram.checkLocal c4234M c4234S 1) c4234t.values = true := by
  decide +kernel
noncomputable def c4234 : VerifiedNonhalting4 := ⟨c4234M,
  GhostNGram.check_neverHalts c4234M c4234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4234t_closed)⟩
noncomputable def c4235M : Machine 4 := unpackMachine4 8578275437
noncomputable def c4235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0f0cc8cf3003c0c10337c3000c0c3030f0ccd
noncomputable def c4235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4235t⟩
theorem c4235t_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235t.values = true := by
  decide +kernel
noncomputable def c4235 : VerifiedNonhalting4 := ⟨c4235M,
  GhostNGram.check_neverHalts c4235M c4235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4235t_closed)⟩
noncomputable def c4236M : Machine 4 := unpackMachine4 8578291437
noncomputable def c4236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c4236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0cc8cf333343cd3f34ff3
noncomputable def c4236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4236tl c4236tr
noncomputable def c4236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4236t⟩
theorem c4236tl_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236tl.values = true := by
  decide +kernel
theorem c4236tr_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236tr.values = true := by
  decide +kernel
theorem c4236t_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4236tl c4236tr (by decide +kernel) c4236tl_closed c4236tr_closed
noncomputable def c4236 : VerifiedNonhalting4 := ⟨c4236M,
  GhostNGram.check_neverHalts c4236M c4236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4236t_closed)⟩
noncomputable def c4237M : Machine 4 := unpackMachine4 8578299437
noncomputable def c4237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d0034c0df037c3c0007f3000c3c3030f00c1
noncomputable def c4237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ffccccf3f3ccc33f0cc0323337ccd0cc8f33
noncomputable def c4237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4237tl c4237tr
noncomputable def c4237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4237t⟩
theorem c4237tl_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237tl.values = true := by
  decide +kernel
theorem c4237tr_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237tr.values = true := by
  decide +kernel
theorem c4237t_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4237tl c4237tr (by decide +kernel) c4237tl_closed c4237tr_closed
noncomputable def c4237 : VerifiedNonhalting4 := ⟨c4237M,
  GhostNGram.check_neverHalts c4237M c4237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4237t_closed)⟩
noncomputable def c4238M : Machine 4 := unpackMachine4 8578315437
noncomputable def c4238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffc3c33233cfc0f30f00c100c3c30fcc0ccd
noncomputable def c4238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4238t⟩
theorem c4238t_closed : every (GhostNGram.checkLocal c4238M c4238S 1) c4238t.values = true := by
  decide +kernel
noncomputable def c4238 : VerifiedNonhalting4 := ⟨c4238M,
  GhostNGram.check_neverHalts c4238M c4238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4238t_closed)⟩
noncomputable def c4239M : Machine 4 := unpackMachine4 8578371437
noncomputable def c4239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0cc8cf333f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c4239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4239t⟩
theorem c4239t_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239t.values = true := by
  decide +kernel
noncomputable def c4239 : VerifiedNonhalting4 := ⟨c4239M,
  GhostNGram.check_neverHalts c4239M c4239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4239t_closed)⟩
noncomputable def c4240M : Machine 4 := unpackMachine4 8578379437
noncomputable def c4240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04f3c0307ff000c3c30f3c0c3c
noncomputable def c4240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf30ff4ffd0cc8ff3
noncomputable def c4240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4240tl c4240tr
noncomputable def c4240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4240t⟩
theorem c4240tl_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tl.values = true := by
  decide +kernel
theorem c4240tr_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tr.values = true := by
  decide +kernel
theorem c4240t_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4240tl c4240tr (by decide +kernel) c4240tl_closed c4240tr_closed
noncomputable def c4240 : VerifiedNonhalting4 := ⟨c4240M,
  GhostNGram.check_neverHalts c4240M c4240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4240t_closed)⟩
noncomputable def c4241M : Machine 4 := unpackMachine4 8578395437
noncomputable def c4241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c4241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3cff33ff433233cfc0f
noncomputable def c4241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4241tl c4241tr
noncomputable def c4241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4241t⟩
theorem c4241tl_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241tl.values = true := by
  decide +kernel
theorem c4241tr_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241tr.values = true := by
  decide +kernel
theorem c4241t_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4241tl c4241tr (by decide +kernel) c4241tl_closed c4241tr_closed
noncomputable def c4241 : VerifiedNonhalting4 := ⟨c4241M,
  GhostNGram.check_neverHalts c4241M c4241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4241t_closed)⟩
noncomputable def c4242M : Machine 4 := unpackMachine4 8597443457
noncomputable def c4242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03c3320038c0e3007c0100c003c30f00c1
noncomputable def c4242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4242t⟩
theorem c4242t_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242t.values = true := by
  decide +kernel
noncomputable def c4242 : VerifiedNonhalting4 := ⟨c4242M,
  GhostNGram.check_neverHalts c4242M c4242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4242t_closed)⟩
noncomputable def c4243M : Machine 4 := unpackMachine4 8607043457
noncomputable def c4243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3038cf3003c0c100c0c3cf004332
noncomputable def c4243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4243t⟩
theorem c4243t_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243t.values = true := by
  decide +kernel
noncomputable def c4243 : VerifiedNonhalting4 := ⟨c4243M,
  GhostNGram.check_neverHalts c4243M c4243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4243t_closed)⟩
noncomputable def c4244M : Machine 4 := unpackMachine4 8639043457
noncomputable def c4244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf30f8cf3f03ff010304c3c00c0330f004332
noncomputable def c4244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4244t⟩
theorem c4244t_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244t.values = true := by
  decide +kernel
noncomputable def c4244 : VerifiedNonhalting4 := ⟨c4244M,
  GhostNGram.check_neverHalts c4244M c4244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4244t_closed)⟩
noncomputable def c4245M : Machine 4 := unpackMachine4 8578243537
noncomputable def c4245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0f040fc0304c3c00c03f03cf0332
noncomputable def c4245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4245t⟩
theorem c4245t_closed : every (GhostNGram.checkLocal c4245M c4245S 1) c4245t.values = true := by
  decide +kernel
noncomputable def c4245 : VerifiedNonhalting4 := ⟨c4245M,
  GhostNGram.check_neverHalts c4245M c4245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4245t_closed)⟩
noncomputable def c4246M : Machine 4 := unpackMachine4 8578251557
noncomputable def c4246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33233cc0c100c003c30f00cd
noncomputable def c4246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4246t⟩
theorem c4246t_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246t.values = true := by
  decide +kernel
noncomputable def c4246 : VerifiedNonhalting4 := ⟨c4246M,
  GhostNGram.check_neverHalts c4246M c4246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4246t_closed)⟩
noncomputable def c4247M : Machine 4 := unpackMachine4 8578259557
noncomputable def c4247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00040c100c0c3cf0f30c1
noncomputable def c4247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cc33f0cccf3ccc8f3200cb0320ccbf32
noncomputable def c4247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4247tl c4247tr
noncomputable def c4247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4247t⟩
theorem c4247tl_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247tl.values = true := by
  decide +kernel
theorem c4247tr_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247tr.values = true := by
  decide +kernel
theorem c4247t_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4247tl c4247tr (by decide +kernel) c4247tl_closed c4247tr_closed
noncomputable def c4247 : VerifiedNonhalting4 := ⟨c4247M,
  GhostNGram.check_neverHalts c4247M c4247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4247t_closed)⟩
noncomputable def c4248M : Machine 4 := unpackMachine4 8578275557
noncomputable def c4248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3003c0cd00c0c3c0304332
noncomputable def c4248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4248t⟩
theorem c4248t_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248t.values = true := by
  decide +kernel
noncomputable def c4248 : VerifiedNonhalting4 := ⟨c4248M,
  GhostNGram.check_neverHalts c4248M c4248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4248t_closed)⟩
noncomputable def c4249M : Machine 4 := unpackMachine4 8578291557
noncomputable def c4249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0cc8cf3f03c0c100c033030f00cd
noncomputable def c4249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4249t⟩
theorem c4249t_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249t.values = true := by
  decide +kernel
noncomputable def c4249 : VerifiedNonhalting4 := ⟨c4249M,
  GhostNGram.check_neverHalts c4249M c4249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4249t_closed)⟩
noncomputable def c4250M : Machine 4 := unpackMachine4 8578299557
noncomputable def c4250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c343010307c3c00c0c3c000400d
noncomputable def c4250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ffccccf3f3ccc33f0cc0323337ccd0cc8f33
noncomputable def c4250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4250tl c4250tr
noncomputable def c4250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4250t⟩
theorem c4250tl_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tl.values = true := by
  decide +kernel
theorem c4250tr_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tr.values = true := by
  decide +kernel
theorem c4250t_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4250tl c4250tr (by decide +kernel) c4250tl_closed c4250tr_closed
noncomputable def c4250 : VerifiedNonhalting4 := ⟨c4250M,
  GhostNGram.check_neverHalts c4250M c4250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4250t_closed)⟩
noncomputable def c4251M : Machine 4 := unpackMachine4 8578307557
noncomputable def c4251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf3030403030f00cd
noncomputable def c4251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4251t⟩
theorem c4251t_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251t.values = true := by
  decide +kernel
noncomputable def c4251 : VerifiedNonhalting4 := ⟨c4251M,
  GhostNGram.check_neverHalts c4251M c4251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4251t_closed)⟩
noncomputable def c4252M : Machine 4 := unpackMachine4 8578315557
noncomputable def c4252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0cd00c0c3c0304332
noncomputable def c4252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4252t⟩
theorem c4252t_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252t.values = true := by
  decide +kernel
noncomputable def c4252 : VerifiedNonhalting4 := ⟨c4252M,
  GhostNGram.check_neverHalts c4252M c4252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4252t_closed)⟩
noncomputable def c4253M : Machine 4 := unpackMachine4 8578331557
noncomputable def c4253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf3030403030f00fd
noncomputable def c4253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4253t⟩
theorem c4253t_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253t.values = true := by
  decide +kernel
noncomputable def c4253 : VerifiedNonhalting4 := ⟨c4253M,
  GhostNGram.check_neverHalts c4253M c4253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4253t_closed)⟩
noncomputable def c4254M : Machine 4 := unpackMachine4 8578355557
noncomputable def c4254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0cc8cf3303c0c100c003c30f00fd
noncomputable def c4254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4254t⟩
theorem c4254t_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254t.values = true := by
  decide +kernel
noncomputable def c4254 : VerifiedNonhalting4 := ⟨c4254M,
  GhostNGram.check_neverHalts c4254M c4254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4254t_closed)⟩
noncomputable def c4255M : Machine 4 := unpackMachine4 8578371557
noncomputable def c4255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f03f40c10f04c3c00c03f03cf0332
noncomputable def c4255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4255t⟩
theorem c4255t_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255t.values = true := by
  decide +kernel
noncomputable def c4255 : VerifiedNonhalting4 := ⟨c4255M,
  GhostNGram.check_neverHalts c4255M c4255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4255t_closed)⟩
noncomputable def c4256M : Machine 4 := unpackMachine4 8578379557
noncomputable def c4256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c103f4f3c00c0c3c0304332
noncomputable def c4256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4256t⟩
theorem c4256t_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256t.values = true := by
  decide +kernel
noncomputable def c4256 : VerifiedNonhalting4 := ⟨c4256M,
  GhostNGram.check_neverHalts c4256M c4256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4256t_closed)⟩
noncomputable def c4257M : Machine 4 := unpackMachine4 8578387557
noncomputable def c4257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333c3f233cfc0f03040fd00c0c3c0cf0332
noncomputable def c4257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4257t⟩
theorem c4257t_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257t.values = true := by
  decide +kernel
noncomputable def c4257 : VerifiedNonhalting4 := ⟨c4257M,
  GhostNGram.check_neverHalts c4257M c4257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4257t_closed)⟩
noncomputable def c4258M : Machine 4 := unpackMachine4 8578395557
noncomputable def c4258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333ccf30fcfc0f03040fd00c0c3c0cf0332
noncomputable def c4258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4258t⟩
theorem c4258t_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258t.values = true := by
  decide +kernel
noncomputable def c4258 : VerifiedNonhalting4 := ⟨c4258M,
  GhostNGram.check_neverHalts c4258M c4258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4258t_closed)⟩
noncomputable def c4259M : Machine 4 := unpackMachine4 8591043577
noncomputable def c4259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3003c33200c0c3c03040ce
noncomputable def c4259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4259t⟩
theorem c4259t_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259t.values = true := by
  decide +kernel
noncomputable def c4259 : VerifiedNonhalting4 := ⟨c4259M,
  GhostNGram.check_neverHalts c4259M c4259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4259t_closed)⟩
noncomputable def c4260M : Machine 4 := unpackMachine4 8597443577
noncomputable def c4260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0338cf3f03c0c100c033030f0332
noncomputable def c4260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4260t⟩
theorem c4260t_closed : every (GhostNGram.checkLocal c4260M c4260S 1) c4260t.values = true := by
  decide +kernel
noncomputable def c4260 : VerifiedNonhalting4 := ⟨c4260M,
  GhostNGram.check_neverHalts c4260M c4260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4260t_closed)⟩
noncomputable def c4261M : Machine 4 := unpackMachine4 8607043577
noncomputable def c4261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc33200c0c3c03040ce
noncomputable def c4261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4261t⟩
theorem c4261t_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261t.values = true := by
  decide +kernel
noncomputable def c4261 : VerifiedNonhalting4 := ⟨c4261M,
  GhostNGram.check_neverHalts c4261M c4261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4261t_closed)⟩
noncomputable def c4262M : Machine 4 := unpackMachine4 8629443577
noncomputable def c4262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0cc80c10f04c3c00c03f03cf00fe
noncomputable def c4262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4262t⟩
theorem c4262t_closed : every (GhostNGram.checkLocal c4262M c4262S 1) c4262t.values = true := by
  decide +kernel
noncomputable def c4262 : VerifiedNonhalting4 := ⟨c4262M,
  GhostNGram.check_neverHalts c4262M c4262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4262t_closed)⟩
noncomputable def c4263M : Machine 4 := unpackMachine4 8632643577
noncomputable def c4263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c3c10cc8f3c00c0c3c03040fe
noncomputable def c4263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4263t⟩
theorem c4263t_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263t.values = true := by
  decide +kernel
noncomputable def c4263 : VerifiedNonhalting4 := ⟨c4263M,
  GhostNGram.check_neverHalts c4263M c4263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4263t_closed)⟩
noncomputable def c4264M : Machine 4 := unpackMachine4 8639043577
noncomputable def c4264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c3ff0f303ccf30fcfc0f03c80c10cc8c3c00c003c0cf00fe
noncomputable def c4264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4264t⟩
theorem c4264t_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264t.values = true := by
  decide +kernel
noncomputable def c4264 : VerifiedNonhalting4 := ⟨c4264M,
  GhostNGram.check_neverHalts c4264M c4264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4264t_closed)⟩
noncomputable def c4265M : Machine 4 := unpackMachine4 8578243597
noncomputable def c4265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33cfc0ffc3c0c100c033030f0332
noncomputable def c4265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4265t⟩
theorem c4265t_closed : every (GhostNGram.checkLocal c4265M c4265S 1) c4265t.values = true := by
  decide +kernel
noncomputable def c4265 : VerifiedNonhalting4 := ⟨c4265M,
  GhostNGram.check_neverHalts c4265M c4265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4265t_closed)⟩
noncomputable def c4266M : Machine 4 := unpackMachine4 9877451217
noncomputable def c4266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3c3320c38cf30304cc100c3030ccc0c0d
noncomputable def c4266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4266t⟩
theorem c4266t_closed : every (GhostNGram.checkLocal c4266M c4266S 1) c4266t.values = true := by
  decide +kernel
noncomputable def c4266 : VerifiedNonhalting4 := ⟨c4266M,
  GhostNGram.check_neverHalts c4266M c4266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4266t_closed)⟩
noncomputable def c4267M : Machine 4 := unpackMachine4 9909451217
noncomputable def c4267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c133043c103c30f000c3030ccc33f0
noncomputable def c4267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf33c343320cf8ff3
noncomputable def c4267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4267tl c4267tr
noncomputable def c4267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4267t⟩
theorem c4267tl_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tl.values = true := by
  decide +kernel
theorem c4267tr_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tr.values = true := by
  decide +kernel
theorem c4267t_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4267tl c4267tr (by decide +kernel) c4267tl_closed c4267tr_closed
noncomputable def c4267 : VerifiedNonhalting4 := ⟨c4267M,
  GhostNGram.check_neverHalts c4267M c4267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4267t_closed)⟩
noncomputable def c4268M : Machine 4 := unpackMachine4 9912651217
noncomputable def c4268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3c3320cf8cf30304cc100c3030ccc0c0d
noncomputable def c4268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4268t⟩
theorem c4268t_closed : every (GhostNGram.checkLocal c4268M c4268S 1) c4268t.values = true := by
  decide +kernel
noncomputable def c4268 : VerifiedNonhalting4 := ⟨c4268M,
  GhostNGram.check_neverHalts c4268M c4268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4268t_closed)⟩
noncomputable def c4269M : Machine 4 := unpackMachine4 9858291237
noncomputable def c4269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf303040300030c0d
noncomputable def c4269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4269t⟩
theorem c4269t_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269t.values = true := by
  decide +kernel
noncomputable def c4269 : VerifiedNonhalting4 := ⟨c4269M,
  GhostNGram.check_neverHalts c4269M c4269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4269t_closed)⟩
noncomputable def c4270M : Machine 4 := unpackMachine4 9858291257
noncomputable def c4270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30370010307c0c00c000c3030001
noncomputable def c4270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cc33200c8c32f0c8c33
noncomputable def c4270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4270tl c4270tr
noncomputable def c4270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4270t⟩
theorem c4270tl_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270tl.values = true := by
  decide +kernel
theorem c4270tr_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270tr.values = true := by
  decide +kernel
theorem c4270t_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4270tl c4270tr (by decide +kernel) c4270tl_closed c4270tr_closed
noncomputable def c4270 : VerifiedNonhalting4 := ⟨c4270M,
  GhostNGram.check_neverHalts c4270M c4270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4270t_closed)⟩
noncomputable def c4271M : Machine 4 := unpackMachine4 9858291277
noncomputable def c4271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13037c0d3033c0c00c000cc0300c1
noncomputable def c4271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c4271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4271tl c4271tr
noncomputable def c4271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4271t⟩
theorem c4271tl_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271tl.values = true := by
  decide +kernel
theorem c4271tr_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271tr.values = true := by
  decide +kernel
theorem c4271t_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4271tl c4271tr (by decide +kernel) c4271tl_closed c4271tr_closed
noncomputable def c4271 : VerifiedNonhalting4 := ⟨c4271M,
  GhostNGram.check_neverHalts c4271M c4271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4271t_closed)⟩
noncomputable def c4272M : Machine 4 := unpackMachine4 9858291297
noncomputable def c4272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c13037c0d3033c0c00c000cc0300c1
noncomputable def c4272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cf0333ccbf3200ccc33
noncomputable def c4272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4272tl c4272tr
noncomputable def c4272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4272t⟩
theorem c4272tl_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tl.values = true := by
  decide +kernel
theorem c4272tr_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tr.values = true := by
  decide +kernel
theorem c4272t_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4272tl c4272tr (by decide +kernel) c4272tl_closed c4272tr_closed
noncomputable def c4272 : VerifiedNonhalting4 := ⟨c4272M,
  GhostNGram.check_neverHalts c4272M c4272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4272t_closed)⟩
noncomputable def c4273M : Machine 4 := unpackMachine4 9858291337
noncomputable def c4273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf303040300030c0d
noncomputable def c4273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4273t⟩
theorem c4273t_closed : every (GhostNGram.checkLocal c4273M c4273S 1) c4273t.values = true := by
  decide +kernel
noncomputable def c4273 : VerifiedNonhalting4 := ⟨c4273M,
  GhostNGram.check_neverHalts c4273M c4273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4273t_closed)⟩
noncomputable def c4274M : Machine 4 := unpackMachine4 9858291357
noncomputable def c4274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0cccf30ccbc0d00c8c3300340010304c0c00c000cf030c0d
noncomputable def c4274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4274t⟩
theorem c4274t_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274t.values = true := by
  decide +kernel
noncomputable def c4274 : VerifiedNonhalting4 := ⟨c4274M,
  GhostNGram.check_neverHalts c4274M c4274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4274t_closed)⟩
noncomputable def c4275M : Machine 4 := unpackMachine4 9858291377
noncomputable def c4275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f33c03c30333c0cff0330c0340032000c0000c003040332
noncomputable def c4275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4275t⟩
theorem c4275t_closed : every (GhostNGram.checkLocal c4275M c4275S 2) c4275t.values = true := by
  decide +kernel
noncomputable def c4275 : VerifiedNonhalting4 := ⟨c4275M,
  GhostNGram.check_neverHalts c4275M c4275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4275t_closed)⟩
noncomputable def c4276M : Machine 4 := unpackMachine4 9858291397
noncomputable def c4276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c4276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc330cc803330cccf3
noncomputable def c4276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4276tl c4276tr
noncomputable def c4276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4276t⟩
theorem c4276tl_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276tl.values = true := by
  decide +kernel
theorem c4276tr_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276tr.values = true := by
  decide +kernel
theorem c4276t_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4276tl c4276tr (by decide +kernel) c4276tl_closed c4276tr_closed
noncomputable def c4276 : VerifiedNonhalting4 := ⟨c4276M,
  GhostNGram.check_neverHalts c4276M c4276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4276t_closed)⟩
noncomputable def c4277M : Machine 4 := unpackMachine4 9858291437
noncomputable def c4277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f033433233cc03c030433000c0c303cc0c0d
noncomputable def c4277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4277t⟩
theorem c4277t_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277t.values = true := by
  decide +kernel
noncomputable def c4277 : VerifiedNonhalting4 := ⟨c4277M,
  GhostNGram.check_neverHalts c4277M c4277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4277t_closed)⟩
noncomputable def c4278M : Machine 4 := unpackMachine4 9858291477
noncomputable def c4278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03c33230cbc32f0cc0c13034c3c00c003cf0f3c0d
noncomputable def c4278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4278t⟩
theorem c4278t_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278t.values = true := by
  decide +kernel
noncomputable def c4278 : VerifiedNonhalting4 := ⟨c4278M,
  GhostNGram.check_neverHalts c4278M c4278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4278t_closed)⟩
noncomputable def c4279M : Machine 4 := unpackMachine4 9858291497
noncomputable def c4279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0f0cc8c33f0cc0c13034c3c00c003cf0f3c0d
noncomputable def c4279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4279t⟩
theorem c4279t_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279t.values = true := by
  decide +kernel
noncomputable def c4279 : VerifiedNonhalting4 := ⟨c4279M,
  GhostNGram.check_neverHalts c4279M c4279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4279t_closed)⟩
noncomputable def c4280M : Machine 4 := unpackMachine4 9858291537
noncomputable def c4280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3c343c1303403c00c00f00304332
noncomputable def c4280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4280t⟩
theorem c4280t_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280t.values = true := by
  decide +kernel
noncomputable def c4280 : VerifiedNonhalting4 := ⟨c4280M,
  GhostNGram.check_neverHalts c4280M c4280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4280t_closed)⟩
noncomputable def c4281M : Machine 4 := unpackMachine4 9858291557
noncomputable def c4281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf3030403000f0c0d
noncomputable def c4281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4281t⟩
theorem c4281t_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281t.values = true := by
  decide +kernel
noncomputable def c4281 : VerifiedNonhalting4 := ⟨c4281M,
  GhostNGram.check_neverHalts c4281M c4281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4281t_closed)⟩
noncomputable def c4282M : Machine 4 := unpackMachine4 9858291577
noncomputable def c4282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f233ccc0f0034c0d00c003c0304332
noncomputable def c4282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4282t⟩
theorem c4282t_closed : every (GhostNGram.checkLocal c4282M c4282S 1) c4282t.values = true := by
  decide +kernel
noncomputable def c4282 : VerifiedNonhalting4 := ⟨c4282M,
  GhostNGram.check_neverHalts c4282M c4282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4282t_closed)⟩
noncomputable def c4283M : Machine 4 := unpackMachine4 9858291597
noncomputable def c4283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f333ccc0f0034c0d00c003c0304332
noncomputable def c4283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4283t⟩
theorem c4283t_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283t.values = true := by
  decide +kernel
noncomputable def c4283 : VerifiedNonhalting4 := ⟨c4283M,
  GhostNGram.check_neverHalts c4283M c4283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4283t_closed)⟩
noncomputable def c4284M : Machine 4 := unpackMachine4 9858299217
noncomputable def c4284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0f0cc8c33f0ccc0df0340c100c00010034032
noncomputable def c4284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4284t⟩
theorem c4284t_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284t.values = true := by
  decide +kernel
noncomputable def c4284 : VerifiedNonhalting4 := ⟨c4284M,
  GhostNGram.check_neverHalts c4284M c4284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4284t_closed)⟩
noncomputable def c4285M : Machine 4 := unpackMachine4 9877507217
noncomputable def c4285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0038cf330340300304332
noncomputable def c4285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4285t⟩
theorem c4285t_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285t.values = true := by
  decide +kernel
noncomputable def c4285 : VerifiedNonhalting4 := ⟨c4285M,
  GhostNGram.check_neverHalts c4285M c4285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4285t_closed)⟩
noncomputable def c4286M : Machine 4 := unpackMachine4 9909507217
noncomputable def c4286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0cc8c0d3c340c100c00f00f0403e
noncomputable def c4286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4286t⟩
theorem c4286t_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286t.values = true := by
  decide +kernel
noncomputable def c4286 : VerifiedNonhalting4 := ⟨c4286M,
  GhostNGram.check_neverHalts c4286M c4286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4286t_closed)⟩
noncomputable def c4287M : Machine 4 := unpackMachine4 9858315217
noncomputable def c4287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0cc03330cccf300c8c0df0340c100c00010034332
noncomputable def c4287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4287t⟩
theorem c4287t_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287t.values = true := by
  decide +kernel
noncomputable def c4287 : VerifiedNonhalting4 := ⟨c4287M,
  GhostNGram.check_neverHalts c4287M c4287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4287t_closed)⟩
noncomputable def c4288M : Machine 4 := unpackMachine4 9858331277
noncomputable def c4288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c4288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c4288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4288tl c4288tr
noncomputable def c4288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4288t⟩
theorem c4288tl_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tl.values = true := by
  decide +kernel
theorem c4288tr_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tr.values = true := by
  decide +kernel
theorem c4288t_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4288tl c4288tr (by decide +kernel) c4288tl_closed c4288tr_closed
noncomputable def c4288 : VerifiedNonhalting4 := ⟨c4288M,
  GhostNGram.check_neverHalts c4288M c4288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4288t_closed)⟩
noncomputable def c4289M : Machine 4 := unpackMachine4 9858331297
noncomputable def c4289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c4289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cf033ccc8f32fcc8c33
noncomputable def c4289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4289tl c4289tr
noncomputable def c4289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4289t⟩
theorem c4289tl_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289tl.values = true := by
  decide +kernel
theorem c4289tr_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289tr.values = true := by
  decide +kernel
theorem c4289t_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4289tl c4289tr (by decide +kernel) c4289tl_closed c4289tr_closed
noncomputable def c4289 : VerifiedNonhalting4 := ⟨c4289M,
  GhostNGram.check_neverHalts c4289M c4289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4289t_closed)⟩
noncomputable def c4290M : Machine 4 := unpackMachine4 9858331337
noncomputable def c4290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03cc3d33f43323033c0c00c3c3000300c1
noncomputable def c4290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4290t⟩
theorem c4290t_closed : every (GhostNGram.checkLocal c4290M c4290S 1) c4290t.values = true := by
  decide +kernel
noncomputable def c4290 : VerifiedNonhalting4 := ⟨c4290M,
  GhostNGram.check_neverHalts c4290M c4290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4290t_closed)⟩
noncomputable def c4291M : Machine 4 := unpackMachine4 9858331397
noncomputable def c4291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40c100f4c3d3033c0c00c0c30f0c0001
noncomputable def c4291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3003cc0f0cc8c3333f7cfd00cbc33
noncomputable def c4291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4291tl c4291tr
noncomputable def c4291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4291t⟩
theorem c4291tl_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291tl.values = true := by
  decide +kernel
theorem c4291tr_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291tr.values = true := by
  decide +kernel
theorem c4291t_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4291tl c4291tr (by decide +kernel) c4291tl_closed c4291tr_closed
noncomputable def c4291 : VerifiedNonhalting4 := ⟨c4291M,
  GhostNGram.check_neverHalts c4291M c4291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4291t_closed)⟩
noncomputable def c4292M : Machine 4 := unpackMachine4 9858331477
noncomputable def c4292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03c332f3f7c32f0ccc3df0f7c3c00c3c300304cfd
noncomputable def c4292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4292t⟩
theorem c4292t_closed : every (GhostNGram.checkLocal c4292M c4292S 1) c4292t.values = true := by
  decide +kernel
noncomputable def c4292 : VerifiedNonhalting4 := ⟨c4292M,
  GhostNGram.check_neverHalts c4292M c4292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4292t_closed)⟩
noncomputable def c4293M : Machine 4 := unpackMachine4 9858331537
noncomputable def c4293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc3ff000c3c30f3c3c3c
noncomputable def c4293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ccf33fcfc0f33f4ffd0f04c3d3cf4332
noncomputable def c4293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4293tl c4293tr
noncomputable def c4293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4293t⟩
theorem c4293tl_closed : every (GhostNGram.checkLocal c4293M c4293S 1) c4293tl.values = true := by
  decide +kernel
theorem c4293tr_closed : every (GhostNGram.checkLocal c4293M c4293S 1) c4293tr.values = true := by
  decide +kernel
theorem c4293t_closed : every (GhostNGram.checkLocal c4293M c4293S 1) c4293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4293tl c4293tr (by decide +kernel) c4293tl_closed c4293tr_closed
noncomputable def c4293 : VerifiedNonhalting4 := ⟨c4293M,
  GhostNGram.check_neverHalts c4293M c4293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4293t_closed)⟩
noncomputable def c4294M : Machine 4 := unpackMachine4 9858331597
noncomputable def c4294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff0f0f3f3c33c3cf000c3c30fcc0ff0
noncomputable def c4294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d0304c3d3ff3ffc0c07c3d
noncomputable def c4294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4294tll c4294tlr
noncomputable def c4294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3300c83320ff4ffdfff4c33
noncomputable def c4294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f3fcfff3f03cccf
noncomputable def c4294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4294trl c4294trr
noncomputable def c4294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4294tl c4294tr
noncomputable def c4294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4294t⟩
theorem c4294tll_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tll.values = true := by
  decide +kernel
theorem c4294tlr_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tlr.values = true := by
  decide +kernel
theorem c4294tl_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4294tll c4294tlr (by decide +kernel) c4294tll_closed c4294tlr_closed
theorem c4294trl_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294trl.values = true := by
  decide +kernel
theorem c4294trr_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294trr.values = true := by
  decide +kernel
theorem c4294tr_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4294trl c4294trr (by decide +kernel) c4294trl_closed c4294trr_closed
theorem c4294t_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4294tl c4294tr (by decide +kernel) c4294tl_closed c4294tr_closed
noncomputable def c4294 : VerifiedNonhalting4 := ⟨c4294M,
  GhostNGram.check_neverHalts c4294M c4294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4294t_closed)⟩
noncomputable def c4295M : Machine 4 := unpackMachine4 9858371237
noncomputable def c4295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33233cc0c100c000c0330c3d
noncomputable def c4295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4295t⟩
theorem c4295t_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295t.values = true := by
  decide +kernel
noncomputable def c4295 : VerifiedNonhalting4 := ⟨c4295M,
  GhostNGram.check_neverHalts c4295M c4295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4295t_closed)⟩
noncomputable def c4296M : Machine 4 := unpackMachine4 9858371257
noncomputable def c4296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30cc8cf3f03c33d00f4c3d030403003c00cc0f04f3d
noncomputable def c4296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4296t⟩
theorem c4296t_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296t.values = true := by
  decide +kernel
noncomputable def c4296 : VerifiedNonhalting4 := ⟨c4296M,
  GhostNGram.check_neverHalts c4296M c4296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4296t_closed)⟩
noncomputable def c4297M : Machine 4 := unpackMachine4 9858371297
noncomputable def c4297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03ff0330c0ccf0330c3cc303d000c80001000c000cc003040332
noncomputable def c4297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4297t⟩
theorem c4297t_closed : every (GhostNGram.checkLocal c4297M c4297S 2) c4297t.values = true := by
  decide +kernel
noncomputable def c4297 : VerifiedNonhalting4 := ⟨c4297M,
  GhostNGram.check_neverHalts c4297M c4297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4297t_closed)⟩
noncomputable def c4298M : Machine 4 := unpackMachine4 9858371337
noncomputable def c4298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0cc8cf3f03c0c100c03300330c3d
noncomputable def c4298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4298t⟩
theorem c4298t_closed : every (GhostNGram.checkLocal c4298M c4298S 1) c4298t.values = true := by
  decide +kernel
noncomputable def c4298 : VerifiedNonhalting4 := ⟨c4298M,
  GhostNGram.check_neverHalts c4298M c4298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4298t_closed)⟩
noncomputable def c4299M : Machine 4 := unpackMachine4 9858371357
noncomputable def c4299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf7c3d0f04c3d0cf7ccc0c040cc00c00f033300c1
noncomputable def c4299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cfc330cc8c333ccfcf3
noncomputable def c4299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4299tl c4299tr
noncomputable def c4299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4299t⟩
theorem c4299tl_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299tl.values = true := by
  decide +kernel
theorem c4299tr_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299tr.values = true := by
  decide +kernel
theorem c4299t_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4299tl c4299tr (by decide +kernel) c4299tl_closed c4299tr_closed
noncomputable def c4299 : VerifiedNonhalting4 := ⟨c4299M,
  GhostNGram.check_neverHalts c4299M c4299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4299t_closed)⟩
noncomputable def c4300M : Machine 4 := unpackMachine4 9858371377
noncomputable def c4300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf303040300330c3d
noncomputable def c4300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4300t⟩
theorem c4300t_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300t.values = true := by
  decide +kernel
noncomputable def c4300 : VerifiedNonhalting4 := ⟨c4300M,
  GhostNGram.check_neverHalts c4300M c4300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4300t_closed)⟩
noncomputable def c4301M : Machine 4 := unpackMachine4 9858371397
noncomputable def c4301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc3d00c00cc0304332
noncomputable def c4301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4301t⟩
theorem c4301t_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301t.values = true := by
  decide +kernel
noncomputable def c4301 : VerifiedNonhalting4 := ⟨c4301M,
  GhostNGram.check_neverHalts c4301M c4301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4301t_closed)⟩
noncomputable def c4302M : Machine 4 := unpackMachine4 9858371437
noncomputable def c4302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c4302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33233cccfd0304c3df0f7cfd
noncomputable def c4302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4302tl c4302tr
noncomputable def c4302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4302t⟩
theorem c4302tl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tl.values = true := by
  decide +kernel
theorem c4302tr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tr.values = true := by
  decide +kernel
theorem c4302t_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4302tl c4302tr (by decide +kernel) c4302tl_closed c4302tr_closed
noncomputable def c4302 : VerifiedNonhalting4 := ⟨c4302M,
  GhostNGram.check_neverHalts c4302M c4302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4302t_closed)⟩
noncomputable def c4303M : Machine 4 := unpackMachine4 9858371457
noncomputable def c4303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0cc8cf3030403003f0c3d
noncomputable def c4303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4303t⟩
theorem c4303t_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303t.values = true := by
  decide +kernel
noncomputable def c4303 : VerifiedNonhalting4 := ⟨c4303M,
  GhostNGram.check_neverHalts c4303M c4303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4303t_closed)⟩
noncomputable def c4304M : Machine 4 := unpackMachine4 9858371497
noncomputable def c4304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403d30f40c100c00f003f03c1
noncomputable def c4304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c4304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4304tl c4304tr
noncomputable def c4304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4304t⟩
theorem c4304tl_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304tl.values = true := by
  decide +kernel
theorem c4304tr_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304tr.values = true := by
  decide +kernel
theorem c4304t_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4304tl c4304tr (by decide +kernel) c4304tl_closed c4304tr_closed
noncomputable def c4304 : VerifiedNonhalting4 := ⟨c4304M,
  GhostNGram.check_neverHalts c4304M c4304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4304t_closed)⟩
noncomputable def c4305M : Machine 4 := unpackMachine4 9858371537
noncomputable def c4305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f3cf43c130f40fc00c03f00304332
noncomputable def c4305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4305t⟩
theorem c4305t_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305t.values = true := by
  decide +kernel
noncomputable def c4305 : VerifiedNonhalting4 := ⟨c4305M,
  GhostNGram.check_neverHalts c4305M c4305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4305t_closed)⟩
noncomputable def c4306M : Machine 4 := unpackMachine4 9858371557
noncomputable def c4306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc3d3cf40c100c00fc0f04332
noncomputable def c4306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4306t⟩
theorem c4306t_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306t.values = true := by
  decide +kernel
noncomputable def c4306 : VerifiedNonhalting4 := ⟨c4306M,
  GhostNGram.check_neverHalts c4306M c4306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4306t_closed)⟩
noncomputable def c4307M : Machine 4 := unpackMachine4 9858371577
noncomputable def c4307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230f433d3cf40c100c00f003f03c1
noncomputable def c4307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f33ccff3f03cccf
noncomputable def c4307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4307tl c4307tr
noncomputable def c4307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4307t⟩
theorem c4307tl_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tl.values = true := by
  decide +kernel
theorem c4307tr_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tr.values = true := by
  decide +kernel
theorem c4307t_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4307tl c4307tr (by decide +kernel) c4307tl_closed c4307tr_closed
noncomputable def c4307 : VerifiedNonhalting4 := ⟨c4307M,
  GhostNGram.check_neverHalts c4307M c4307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4307t_closed)⟩
noncomputable def c4308M : Machine 4 := unpackMachine4 9858371597
noncomputable def c4308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230f433d3cf40c100c00f003f03c1
noncomputable def c4308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fccff3f03cccf
noncomputable def c4308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4308tl c4308tr
noncomputable def c4308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4308t⟩
theorem c4308tl_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308tl.values = true := by
  decide +kernel
theorem c4308tr_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308tr.values = true := by
  decide +kernel
theorem c4308t_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4308tl c4308tr (by decide +kernel) c4308tl_closed c4308tr_closed
noncomputable def c4308 : VerifiedNonhalting4 := ⟨c4308M,
  GhostNGram.check_neverHalts c4308M c4308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4308t_closed)⟩
noncomputable def c4309M : Machine 4 := unpackMachine4 9858379217
noncomputable def c4309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cf3d03f43c100c00c130f4332
noncomputable def c4309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4309t⟩
theorem c4309t_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309t.values = true := by
  decide +kernel
noncomputable def c4309 : VerifiedNonhalting4 := ⟨c4309M,
  GhostNGram.check_neverHalts c4309M c4309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4309t_closed)⟩
noncomputable def c4310M : Machine 4 := unpackMachine4 9877587217
noncomputable def c4310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0338cf3f03cc3d00c03300304332
noncomputable def c4310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4310t⟩
theorem c4310t_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310t.values = true := by
  decide +kernel
noncomputable def c4310 : VerifiedNonhalting4 := ⟨c4310M,
  GhostNGram.check_neverHalts c4310M c4310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4310t_closed)⟩
noncomputable def c4311M : Machine 4 := unpackMachine4 9909587217
noncomputable def c4311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f0cc8c3d3cf40c100c03f00f040fe
noncomputable def c4311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4311t⟩
theorem c4311t_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311t.values = true := by
  decide +kernel
noncomputable def c4311 : VerifiedNonhalting4 := ⟨c4311M,
  GhostNGram.check_neverHalts c4311M c4311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4311t_closed)⟩
noncomputable def c4312M : Machine 4 := unpackMachine4 9858395217
noncomputable def c4312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8c333cf7f3d00c8c3df0f40c100c030100f433d
noncomputable def c4312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033fcf3303c0f33ccff3333cfc0f
noncomputable def c4312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4312tl c4312tr
noncomputable def c4312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4312t⟩
theorem c4312tl_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tl.values = true := by
  decide +kernel
theorem c4312tr_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tr.values = true := by
  decide +kernel
theorem c4312t_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4312tl c4312tr (by decide +kernel) c4312tl_closed c4312tr_closed
noncomputable def c4312 : VerifiedNonhalting4 := ⟨c4312M,
  GhostNGram.check_neverHalts c4312M c4312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4312t_closed)⟩
noncomputable def c4313M : Machine 4 := unpackMachine4 11157443237
noncomputable def c4313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f3038cf303040300030332
noncomputable def c4313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4313t⟩
theorem c4313t_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313t.values = true := by
  decide +kernel
noncomputable def c4313 : VerifiedNonhalting4 := ⟨c4313M,
  GhostNGram.check_neverHalts c4313M c4313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4313t_closed)⟩
noncomputable def c4314M : Machine 4 := unpackMachine4 11157443257
noncomputable def c4314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb0010307c0c00c000c3030001
noncomputable def c4314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cfc0ef0c83323038c33
noncomputable def c4314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4314tl c4314tr
noncomputable def c4314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4314t⟩
theorem c4314tl_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314tl.values = true := by
  decide +kernel
theorem c4314tr_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314tr.values = true := by
  decide +kernel
theorem c4314t_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4314tl c4314tr (by decide +kernel) c4314tl_closed c4314tr_closed
noncomputable def c4314 : VerifiedNonhalting4 := ⟨c4314M,
  GhostNGram.check_neverHalts c4314M c4314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4314t_closed)⟩
noncomputable def c4315M : Machine 4 := unpackMachine4 11157443277
noncomputable def c4315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c100cb0323033c0c00c000cc0300c1
noncomputable def c4315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cfc0e3ccbf323038c33
noncomputable def c4315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4315tl c4315tr
noncomputable def c4315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4315t⟩
theorem c4315tl_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315tl.values = true := by
  decide +kernel
theorem c4315tr_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315tr.values = true := by
  decide +kernel
theorem c4315t_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4315tl c4315tr (by decide +kernel) c4315tl_closed c4315tr_closed
noncomputable def c4315 : VerifiedNonhalting4 := ⟨c4315M,
  GhostNGram.check_neverHalts c4315M c4315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4315t_closed)⟩
noncomputable def c4316M : Machine 4 := unpackMachine4 11157443297
noncomputable def c4316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0c10ccb3323033c0c00c000cc0300c1
noncomputable def c4316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cf033303bc0e00ccc33
noncomputable def c4316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4316tl c4316tr
noncomputable def c4316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4316t⟩
theorem c4316tl_closed : every (GhostNGram.checkLocal c4316M c4316S 1) c4316tl.values = true := by
  decide +kernel
theorem c4316tr_closed : every (GhostNGram.checkLocal c4316M c4316S 1) c4316tr.values = true := by
  decide +kernel
theorem c4316t_closed : every (GhostNGram.checkLocal c4316M c4316S 1) c4316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4316tl c4316tr (by decide +kernel) c4316tl_closed c4316tr_closed
noncomputable def c4316 : VerifiedNonhalting4 := ⟨c4316M,
  GhostNGram.check_neverHalts c4316M c4316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4316t_closed)⟩
noncomputable def c4317M : Machine 4 := unpackMachine4 11157443337
noncomputable def c4317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f3038cf303040300030332
noncomputable def c4317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4317t⟩
theorem c4317t_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317t.values = true := by
  decide +kernel
noncomputable def c4317 : VerifiedNonhalting4 := ⟨c4317M,
  GhostNGram.check_neverHalts c4317M c4317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4317t_closed)⟩
noncomputable def c4318M : Machine 4 := unpackMachine4 11157443357
noncomputable def c4318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccf00f0c0ccf033fc0cc003200cc80001000c0000c00304300e
noncomputable def c4318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4318t⟩
theorem c4318t_closed : every (GhostNGram.checkLocal c4318M c4318S 2) c4318t.values = true := by
  decide +kernel
noncomputable def c4318 : VerifiedNonhalting4 := ⟨c4318M,
  GhostNGram.check_neverHalts c4318M c4318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4318t_closed)⟩
noncomputable def c4319M : Machine 4 := unpackMachine4 11157443377
noncomputable def c4319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f30ccc0ef03bc330cc80c100c8c0c00c000cf03000e
noncomputable def c4319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4319t⟩
theorem c4319t_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319t.values = true := by
  decide +kernel
noncomputable def c4319 : VerifiedNonhalting4 := ⟨c4319M,
  GhostNGram.check_neverHalts c4319M c4319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4319t_closed)⟩
noncomputable def c4320M : Machine 4 := unpackMachine4 11157443397
noncomputable def c4320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380320ccbc0c00c000c30300c1
noncomputable def c4320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc33f03803330cccf3
noncomputable def c4320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4320tl c4320tr
noncomputable def c4320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4320t⟩
theorem c4320tl_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320tl.values = true := by
  decide +kernel
theorem c4320tr_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320tr.values = true := by
  decide +kernel
theorem c4320t_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4320tl c4320tr (by decide +kernel) c4320tl_closed c4320tr_closed
noncomputable def c4320 : VerifiedNonhalting4 := ⟨c4320M,
  GhostNGram.check_neverHalts c4320M c4320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4320t_closed)⟩
noncomputable def c4321M : Machine 4 := unpackMachine4 11157443457
noncomputable def c4321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0038c0e33cc0c100c003c3004332
noncomputable def c4321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4321t⟩
theorem c4321t_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321t.values = true := by
  decide +kernel
noncomputable def c4321 : VerifiedNonhalting4 := ⟨c4321M,
  GhostNGram.check_neverHalts c4321M c4321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4321t_closed)⟩
noncomputable def c4322M : Machine 4 := unpackMachine4 11157443477
noncomputable def c4322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03fc0e0cc8c0ef0cc0c130c8c3c00c003cf0f3c32
noncomputable def c4322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4322t⟩
theorem c4322t_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322t.values = true := by
  decide +kernel
noncomputable def c4322 : VerifiedNonhalting4 := ⟨c4322M,
  GhostNGram.check_neverHalts c4322M c4322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4322t_closed)⟩
noncomputable def c4323M : Machine 4 := unpackMachine4 11157443497
noncomputable def c4323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0ff038c33f0cc0c10cc8c3c00c003cf0f0c0e
noncomputable def c4323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4323t⟩
theorem c4323t_closed : every (GhostNGram.checkLocal c4323M c4323S 1) c4323t.values = true := by
  decide +kernel
noncomputable def c4323 : VerifiedNonhalting4 := ⟨c4323M,
  GhostNGram.check_neverHalts c4323M c4323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4323t_closed)⟩
noncomputable def c4324M : Machine 4 := unpackMachine4 11157443537
noncomputable def c4324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f30383c10cc803c00c00f00304f0e
noncomputable def c4324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4324t⟩
theorem c4324t_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324t.values = true := by
  decide +kernel
noncomputable def c4324 : VerifiedNonhalting4 := ⟨c4324M,
  GhostNGram.check_neverHalts c4324M c4324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4324t_closed)⟩
noncomputable def c4325M : Machine 4 := unpackMachine4 11157443557
noncomputable def c4325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f3038cf3030403000f0332
noncomputable def c4325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4325t⟩
theorem c4325t_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325t.values = true := by
  decide +kernel
noncomputable def c4325 : VerifiedNonhalting4 := ⟨c4325M,
  GhostNGram.check_neverHalts c4325M c4325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4325t_closed)⟩
noncomputable def c4326M : Machine 4 := unpackMachine4 11157443577
noncomputable def c4326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e33ccc0f0cc80f200c003c030400e
noncomputable def c4326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4326t⟩
theorem c4326t_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326t.values = true := by
  decide +kernel
noncomputable def c4326 : VerifiedNonhalting4 := ⟨c4326M,
  GhostNGram.check_neverHalts c4326M c4326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4326t_closed)⟩
noncomputable def c4327M : Machine 4 := unpackMachine4 11157443597
noncomputable def c4327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f333ccc0f0cc800e00c003c0304c0e
noncomputable def c4327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4327t⟩
theorem c4327t_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327t.values = true := by
  decide +kernel
noncomputable def c4327 : VerifiedNonhalting4 := ⟨c4327M,
  GhostNGram.check_neverHalts c4327M c4327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4327t_closed)⟩
noncomputable def c4328M : Machine 4 := unpackMachine4 11160691217
noncomputable def c4328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f3038cf300340300304332
noncomputable def c4328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4328t⟩
theorem c4328t_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328t.values = true := by
  decide +kernel
noncomputable def c4328 : VerifiedNonhalting4 := ⟨c4328M,
  GhostNGram.check_neverHalts c4328M c4328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4328t_closed)⟩
noncomputable def c4329M : Machine 4 := unpackMachine4 11160771217
noncomputable def c4329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f303803d0cc80c100c00f00f04f0e
noncomputable def c4329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4329t⟩
theorem c4329t_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329t.values = true := by
  decide +kernel
noncomputable def c4329 : VerifiedNonhalting4 := ⟨c4329M,
  GhostNGram.check_neverHalts c4329M c4329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4329t_closed)⟩
noncomputable def c4330M : Machine 4 := unpackMachine4 11173467217
noncomputable def c4330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c4330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f8cf3f3cf03e3ccbf3200f8c3e
noncomputable def c4330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4330tl c4330tr
noncomputable def c4330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4330t⟩
theorem c4330tl_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330tl.values = true := by
  decide +kernel
theorem c4330tr_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330tr.values = true := by
  decide +kernel
theorem c4330t_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4330tl c4330tr (by decide +kernel) c4330tl_closed c4330tr_closed
noncomputable def c4330 : VerifiedNonhalting4 := ⟨c4330M,
  GhostNGram.check_neverHalts c4330M c4330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4330t_closed)⟩
noncomputable def c4331M : Machine 4 := unpackMachine4 11173547217
noncomputable def c4331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3ef0f8cf333f7cfd00c3c300304332
noncomputable def c4331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4331t⟩
theorem c4331t_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331t.values = true := by
  decide +kernel
noncomputable def c4331 : VerifiedNonhalting4 := ⟨c4331M,
  GhostNGram.check_neverHalts c4331M c4331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4331t_closed)⟩
noncomputable def c4332M : Machine 4 := unpackMachine4 11189443237
noncomputable def c4332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e33cc0c100c000c0330332
noncomputable def c4332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4332t⟩
theorem c4332t_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332t.values = true := by
  decide +kernel
noncomputable def c4332 : VerifiedNonhalting4 := ⟨c4332M,
  GhostNGram.check_neverHalts c4332M c4332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4332t_closed)⟩
noncomputable def c4333M : Machine 4 := unpackMachine4 11189443277
noncomputable def c4333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff33cf8cf3f03cc3e0cc803e030403003c00cc0f0433e
noncomputable def c4333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4333t⟩
theorem c4333t_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333t.values = true := by
  decide +kernel
noncomputable def c4333 : VerifiedNonhalting4 := ⟨c4333M,
  GhostNGram.check_neverHalts c4333M c4333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4333t_closed)⟩
noncomputable def c4334M : Machine 4 := unpackMachine4 11189443297
noncomputable def c4334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cbccc00c00cc33300c1
noncomputable def c4334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03fc3330fbc3e30cccf3
noncomputable def c4334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4334tl c4334tr
noncomputable def c4334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4334t⟩
theorem c4334tl_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tl.values = true := by
  decide +kernel
theorem c4334tr_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tr.values = true := by
  decide +kernel
theorem c4334t_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4334tl c4334tr (by decide +kernel) c4334tl_closed c4334tr_closed
noncomputable def c4334 : VerifiedNonhalting4 := ⟨c4334M,
  GhostNGram.check_neverHalts c4334M c4334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4334t_closed)⟩
noncomputable def c4335M : Machine 4 := unpackMachine4 11189443337
noncomputable def c4335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f30f8cf3f03c0c100c03300330332
noncomputable def c4335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4335t⟩
theorem c4335t_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335t.values = true := by
  decide +kernel
noncomputable def c4335 : VerifiedNonhalting4 := ⟨c4335M,
  GhostNGram.check_neverHalts c4335M c4335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4335t_closed)⟩
noncomputable def c4336M : Machine 4 := unpackMachine4 11189443377
noncomputable def c4336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f8cf303040300330332
noncomputable def c4336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4336t⟩
theorem c4336t_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336t.values = true := by
  decide +kernel
noncomputable def c4336 : VerifiedNonhalting4 := ⟨c4336M,
  GhostNGram.check_neverHalts c4336M c4336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4336t_closed)⟩
noncomputable def c4337M : Machine 4 := unpackMachine4 11189443397
noncomputable def c4337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc33200c00cc0304c3e
noncomputable def c4337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4337t⟩
theorem c4337t_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337t.values = true := by
  decide +kernel
noncomputable def c4337 : VerifiedNonhalting4 := ⟨c4337M,
  GhostNGram.check_neverHalts c4337M c4337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4337t_closed)⟩
noncomputable def c4338M : Machine 4 := unpackMachine4 11189443477
noncomputable def c4338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f8cf3030403003f0332
noncomputable def c4338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4338t⟩
theorem c4338t_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338t.values = true := by
  decide +kernel
noncomputable def c4338 : VerifiedNonhalting4 := ⟨c4338M,
  GhostNGram.check_neverHalts c4338M c4338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4338t_closed)⟩
noncomputable def c4339M : Machine 4 := unpackMachine4 11189443497
noncomputable def c4339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f833200f80c100c00f003f03c1
noncomputable def c4339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f33ccff3303cf0f
noncomputable def c4339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4339tl c4339tr
noncomputable def c4339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4339t⟩
theorem c4339tl_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tl.values = true := by
  decide +kernel
theorem c4339tr_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tr.values = true := by
  decide +kernel
theorem c4339t_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4339tl c4339tr (by decide +kernel) c4339tl_closed c4339tr_closed
noncomputable def c4339 : VerifiedNonhalting4 := ⟨c4339M,
  GhostNGram.check_neverHalts c4339M c4339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4339t_closed)⟩
noncomputable def c4340M : Machine 4 := unpackMachine4 11189443537
noncomputable def c4340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f30f83c10cc80fc00c03f00304f3e
noncomputable def c4340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4340t⟩
theorem c4340t_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340t.values = true := by
  decide +kernel
noncomputable def c4340 : VerifiedNonhalting4 := ⟨c4340M,
  GhostNGram.check_neverHalts c4340M c4340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4340t_closed)⟩
noncomputable def c4341M : Machine 4 := unpackMachine4 11189443557
noncomputable def c4341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3c33230f80c100c00fc0f04f3e
noncomputable def c4341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4341t⟩
theorem c4341t_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341t.values = true := by
  decide +kernel
noncomputable def c4341 : VerifiedNonhalting4 := ⟨c4341M,
  GhostNGram.check_neverHalts c4341M c4341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4341t_closed)⟩
noncomputable def c4342M : Machine 4 := unpackMachine4 11189443577
noncomputable def c4342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc83f230f80c100c00f003f03c1
noncomputable def c4342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f33ccff3f03cccf
noncomputable def c4342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4342tl c4342tr
noncomputable def c4342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4342t⟩
theorem c4342tl_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tl.values = true := by
  decide +kernel
theorem c4342tr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tr.values = true := by
  decide +kernel
theorem c4342t_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4342tl c4342tr (by decide +kernel) c4342tl_closed c4342tr_closed
noncomputable def c4342 : VerifiedNonhalting4 := ⟨c4342M,
  GhostNGram.check_neverHalts c4342M c4342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4342t_closed)⟩
noncomputable def c4343M : Machine 4 := unpackMachine4 11189443597
noncomputable def c4343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0cc8c3e0cf80c100c00f003f03c1
noncomputable def c4343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fccff3f03cccf
noncomputable def c4343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4343tl c4343tr
noncomputable def c4343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4343t⟩
theorem c4343tl_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343tl.values = true := by
  decide +kernel
theorem c4343tr_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343tr.values = true := by
  decide +kernel
theorem c4343t_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4343tl c4343tr (by decide +kernel) c4343tl_closed c4343tr_closed
noncomputable def c4343 : VerifiedNonhalting4 := ⟨c4343M,
  GhostNGram.check_neverHalts c4343M c4343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4343t_closed)⟩
noncomputable def c4344M : Machine 4 := unpackMachine4 11192691217
noncomputable def c4344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f30f8cf3f03c0cd00c03300304332
noncomputable def c4344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4344t⟩
theorem c4344t_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344t.values = true := by
  decide +kernel
noncomputable def c4344 : VerifiedNonhalting4 := ⟨c4344M,
  GhostNGram.check_neverHalts c4344M c4344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4344t_closed)⟩
noncomputable def c4345M : Machine 4 := unpackMachine4 11192771217
noncomputable def c4345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccf33fcff0f30f80fd0cc80c100c03f00f04f3e
noncomputable def c4345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4345t⟩
theorem c4345t_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345t.values = true := by
  decide +kernel
noncomputable def c4345 : VerifiedNonhalting4 := ⟨c4345M,
  GhostNGram.check_neverHalts c4345M c4345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4345t_closed)⟩
noncomputable def c4346M : Machine 4 := unpackMachine4 14978251237
noncomputable def c4346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3ffccb3323cc8cf3f3370c1333700c00c3c300304332
noncomputable def c4346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4346t⟩
theorem c4346t_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346t.values = true := by
  decide +kernel
noncomputable def c4346 : VerifiedNonhalting4 := ⟨c4346M,
  GhostNGram.check_neverHalts c4346M c4346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4346t_closed)⟩
noncomputable def c4347M : Machine 4 := unpackMachine4 14978251257
noncomputable def c4347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c304ccdf33400100c3c30c0300c1
noncomputable def c4347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c4347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4347tl c4347tr
noncomputable def c4347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4347t⟩
theorem c4347tl_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tl.values = true := by
  decide +kernel
theorem c4347tr_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tr.values = true := by
  decide +kernel
theorem c4347t_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4347tl c4347tr (by decide +kernel) c4347tl_closed c4347tr_closed
noncomputable def c4347 : VerifiedNonhalting4 := ⟨c4347M,
  GhostNGram.check_neverHalts c4347M c4347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4347t_closed)⟩
noncomputable def c4348M : Machine 4 := unpackMachine4 14978251277
noncomputable def c4348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340c100c3c30c0330c1
noncomputable def c4348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33ccc8f32fccbc33
noncomputable def c4348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4348tl c4348tr
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4348t⟩
theorem c4348tl_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348tl.values = true := by
  decide +kernel
theorem c4348tr_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348tr.values = true := by
  decide +kernel
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4348tl c4348tr (by decide +kernel) c4348tl_closed c4348tr_closed
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 14978251337
noncomputable def c4349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3337ccd0ccb00c0307c3000c0c3000300cd
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4349t⟩
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 1) c4349t.values = true := by
  decide +kernel
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 14978251377
noncomputable def c4350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff0c8332f0ccccdf33700c00c3c300304c32
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4350t⟩
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 1) c4350t.values = true := by
  decide +kernel
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 14978251477
noncomputable def c4351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cff32ccc8f32f0ccc323337ccd0304030f0c303cc304332
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4351t⟩
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  decide +kernel
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 14978251537
noncomputable def c4352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcf3f03fcc3f3c3c03f0cfcffc03f03fc0cf000c3c30f3c303c
noncomputable def c4352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33233cfc3f3f37ccd0f343c1fff00c13337fcd
noncomputable def c4352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4352tl c4352tr
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4352t⟩
theorem c4352tl_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352tl.values = true := by
  decide +kernel
theorem c4352tr_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352tr.values = true := by
  decide +kernel
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4352tl c4352tr (by decide +kernel) c4352tl_closed c4352tr_closed
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 14978251577
noncomputable def c4353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fc33233cbcf20304ccd00c3c30c0f3ccd
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4353t⟩
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353t.values = true := by
  decide +kernel
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 14978259217
noncomputable def c4354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c034ccdf3340c100c3c3000070c1
noncomputable def c4354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c4354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4354tl c4354tr
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4354t⟩
theorem c4354tl_closed : every (GhostNGram.checkLocal c4354M c4354S 1) c4354tl.values = true := by
  decide +kernel
theorem c4354tr_closed : every (GhostNGram.checkLocal c4354M c4354S 1) c4354tr.values = true := by
  decide +kernel
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 1) c4354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4354tl c4354tr (by decide +kernel) c4354tl_closed c4354tr_closed
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 14981467217
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3fc038f32fcc8cf30cc8ccdf3340c100c3c30c307332
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 1) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
noncomputable def c4356M : Machine 4 := unpackMachine4 14984667217
noncomputable def c4356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c3c3000070c1
noncomputable def c4356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cf00eccc8f32fcc8c33
noncomputable def c4356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4356tl c4356tr
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4356t⟩
theorem c4356tl_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tl.values = true := by
  decide +kernel
theorem c4356tr_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tr.values = true := by
  decide +kernel
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4356tl c4356tr (by decide +kernel) c4356tl_closed c4356tr_closed
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 14987867217
noncomputable def c4357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbccd00cb0c100c3c300304ccd
noncomputable def c4357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc333ccbf32c03bc33
noncomputable def c4357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4357tl c4357tr
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4357t⟩
theorem c4357tl_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357tl.values = true := by
  decide +kernel
theorem c4357tr_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357tr.values = true := by
  decide +kernel
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4357tl c4357tr (by decide +kernel) c4357tl_closed c4357tr_closed
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 14991067217
noncomputable def c4358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbccd0ccb0c100c3c300304ccd
noncomputable def c4358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33fccb00e00cfc33
noncomputable def c4358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4358tl c4358tr
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4358t⟩
theorem c4358tl_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358tl.values = true := by
  decide +kernel
theorem c4358tr_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358tr.values = true := by
  decide +kernel
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4358tl c4358tr (by decide +kernel) c4358tl_closed c4358tr_closed
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 14997467217
noncomputable def c4359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f0cc800ec0380cd3337c3000c0c300307ccd
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4359t⟩
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359t.values = true := by
  decide +kernel
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 15000667217
noncomputable def c4360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323337ccd303400dc037c0d0304c01f00400100c3c30c0070c1
noncomputable def c4360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf330ccc0ef03bc330038f32fcc833230cbc32cccb00e
noncomputable def c4360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4360tl c4360tr
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4360t⟩
theorem c4360tl_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360tl.values = true := by
  decide +kernel
theorem c4360tr_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360tr.values = true := by
  decide +kernel
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4360tl c4360tr (by decide +kernel) c4360tl_closed c4360tr_closed
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 15003867217
noncomputable def c4361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f0ccb00ef0cfccd30c80c100c3c303337c32
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4361t⟩
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361t.values = true := by
  decide +kernel
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 15007067217
noncomputable def c4362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ff00e30cfc333337ccd00c3c300304332
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4362t⟩
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362t.values = true := by
  decide +kernel
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 15013467217
noncomputable def c4363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c4363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cc03eccc8f32fccb03e
noncomputable def c4363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4363tl c4363tr
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4363t⟩
theorem c4363tl_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363tl.values = true := by
  decide +kernel
theorem c4363tr_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363tr.values = true := by
  decide +kernel
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4363tl c4363tr (by decide +kernel) c4363tl_closed c4363tr_closed
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 15016667217
noncomputable def c4364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cc03e3ccbf32c0f83323337ccd0304030f0c0c01c307332
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4364t⟩
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  decide +kernel
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 15019867217
noncomputable def c4365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cf03e3ccbf32f0cc332f334c32c304030f0c00c13337332
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4365t⟩
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  decide +kernel
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 15023067217
noncomputable def c4366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccc33fccb03ef0cf332f334332c304030f0c00c13334f32
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4366t⟩
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  decide +kernel
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 15032667217
noncomputable def c4367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcd03334f3cd3ff040cc13cf04f0cd00307f3f0fffc3f0f0000c3f030ff3c0f0c1
noncomputable def c4367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f0f3cfcffe0c3ccf03ff33f83f3ef03f8333ef00f8033e03cfbc3fe
noncomputable def c4367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c4367tl c4367tr
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4367t⟩
theorem c4367tl_closed : every (GhostNGram.checkLocal c4367M c4367S 2) c4367tl.values = true := by
  decide +kernel
theorem c4367tr_closed : every (GhostNGram.checkLocal c4367M c4367S 2) c4367tr.values = true := by
  decide +kernel
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 2) c4367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c4367tl c4367tr (by decide +kernel) c4367tl_closed c4367tr_closed
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 15035867217
noncomputable def c4368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fccf2f3cb03e3337ccd00c3c300304332
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4368t⟩
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  decide +kernel
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 15039067217
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff03e33cfcf33337ccd00c3c300304332
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 14978275217
noncomputable def c4370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c4370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03fc0fccf3ccc8f32fccbcf3
noncomputable def c4370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4370tl c4370tr
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4370t⟩
theorem c4370tl_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tl.values = true := by
  decide +kernel
theorem c4370tr_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tr.values = true := by
  decide +kernel
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4370tl c4370tr (by decide +kernel) c4370tl_closed c4370tr_closed
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 14978291257
noncomputable def c4371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf33ccbccd0ccbf32c307f0c030430c00c3c303c30ccd
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4371t⟩
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 1) c4371t.values = true := by
  decide +kernel
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 14978291277
noncomputable def c4372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c1c304ccdcc30f0c00c3c300c33f0c
noncomputable def c4372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330fc0f2ccc8f32fccb0f2
noncomputable def c4372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4372tl c4372tr
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4372t⟩
theorem c4372tl_closed : every (GhostNGram.checkLocal c4372M c4372S 1) c4372tl.values = true := by
  decide +kernel
theorem c4372tr_closed : every (GhostNGram.checkLocal c4372M c4372S 1) c4372tr.values = true := by
  decide +kernel
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 1) c4372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4372tl c4372tr (by decide +kernel) c4372tl_closed c4372tr_closed
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
noncomputable def c4373M : Machine 4 := unpackMachine4 14978291297
noncomputable def c4373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c1c304ccdcc30f0c00c3c300c33f0c
noncomputable def c4373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330fc0f3ccc8f32fccb0f3
noncomputable def c4373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4373tl c4373tr
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4373t⟩
theorem c4373tl_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373tl.values = true := by
  decide +kernel
theorem c4373tr_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373tr.values = true := by
  decide +kernel
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4373tl c4373tr (by decide +kernel) c4373tl_closed c4373tr_closed
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 14978291337
noncomputable def c4374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c4374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfc3ffcfffcd0ccbccd0304ccd3f34cf3
noncomputable def c4374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4374tl c4374tr
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4374t⟩
theorem c4374tl_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374tl.values = true := by
  decide +kernel
theorem c4374tr_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374tr.values = true := by
  decide +kernel
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4374tl c4374tr (by decide +kernel) c4374tl_closed c4374tr_closed
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 14978291357
noncomputable def c4375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c4375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0df034001fc33cccff300c1
noncomputable def c4375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4375tll c4375tlr
noncomputable def c4375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330cc8c33f0cffcd3337ccd3f34032
noncomputable def c4375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff333cfcf33fcfc3f
noncomputable def c4375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4375trl c4375trr
noncomputable def c4375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4375tl c4375tr
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4375t⟩
theorem c4375tll_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tll.values = true := by
  decide +kernel
theorem c4375tlr_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tlr.values = true := by
  decide +kernel
theorem c4375tl_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4375tll c4375tlr (by decide +kernel) c4375tll_closed c4375tlr_closed
theorem c4375trl_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375trl.values = true := by
  decide +kernel
theorem c4375trr_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375trr.values = true := by
  decide +kernel
theorem c4375tr_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4375trl c4375trr (by decide +kernel) c4375trl_closed c4375trr_closed
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4375tl c4375tr (by decide +kernel) c4375tl_closed c4375tr_closed
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 14978291397
noncomputable def c4376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c4376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337fcc3c33f0cf3300c1
noncomputable def c4376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c4376tll c4376tlr
noncomputable def c4376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc33ff3433200cfc33
noncomputable def c4376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffcc03f30fcf3f
noncomputable def c4376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c4376trl c4376trr
noncomputable def c4376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4376tl c4376tr
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4376t⟩
theorem c4376tll_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376tll.values = true := by
  decide +kernel
theorem c4376tlr_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376tlr.values = true := by
  decide +kernel
theorem c4376tl_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c4376tll c4376tlr (by decide +kernel) c4376tll_closed c4376tlr_closed
theorem c4376trl_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376trl.values = true := by
  decide +kernel
theorem c4376trr_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376trr.values = true := by
  decide +kernel
theorem c4376tr_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c4376trl c4376trr (by decide +kernel) c4376trl_closed c4376trr_closed
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4376tl c4376tr (by decide +kernel) c4376tl_closed c4376tr_closed
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 14978291437
noncomputable def c4377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c4377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfcfcdff37ccd0304ccd0f34332
noncomputable def c4377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4377tl c4377tr
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4377t⟩
theorem c4377tl_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tl.values = true := by
  decide +kernel
theorem c4377tr_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tr.values = true := by
  decide +kernel
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4377tl c4377tr (by decide +kernel) c4377tl_closed c4377tr_closed
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 14978291477
noncomputable def c4378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fccf2f334332f3cbf3c030433c00c3c303cf0ccd
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4378t⟩
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  decide +kernel
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 14978291497
noncomputable def c4379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc3ff33433233cff3c030433c00c3c303cf0ccd
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4379t⟩
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  decide +kernel
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 14978291537
noncomputable def c4380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf033c3cf00fcffc3cf00fc3f3000c3c3003c3c3c
noncomputable def c4380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3fff37ccd3f343c1fff00c13334332
noncomputable def c4380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4380tl c4380tr
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4380t⟩
theorem c4380tl_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380tl.values = true := by
  decide +kernel
theorem c4380tr_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380tr.values = true := by
  decide +kernel
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4380tl c4380tr (by decide +kernel) c4380tl_closed c4380tr_closed
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 14978291557
noncomputable def c4381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffc0cf0f3cfcf3cf0ffc033000c3c30fcc3c3c
noncomputable def c4381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfc3ffcfffcd0ccbccd0334ccd3f34cf3
noncomputable def c4381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4381tl c4381tr
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4381t⟩
theorem c4381tl_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381tl.values = true := by
  decide +kernel
theorem c4381tr_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381tr.values = true := by
  decide +kernel
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4381tl c4381tr (by decide +kernel) c4381tl_closed c4381tr_closed
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 14978291597
noncomputable def c4382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0304ccdf3f0f3cfcf3ffcf0f3ff030f3f3000c3c30f3c033c
noncomputable def c4382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fff3f03ffcfff0fcff330fc0f3ff3433233ccf3f
noncomputable def c4382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4382tl c4382tr
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4382t⟩
theorem c4382tl_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382tl.values = true := by
  decide +kernel
theorem c4382tr_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382tr.values = true := by
  decide +kernel
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4382tl c4382tr (by decide +kernel) c4382tl_closed c4382tr_closed
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 14978299217
noncomputable def c4383tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3c21082d000f28420b56d6800392500003941c7407580039256b5a000e494000420e20100012838805ad4800018000000000600eb480001800000000c804000421071d
noncomputable def c4383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a39420d5ad68e508356b5b28420d40758e508353ada39420d4075ca108353adb28420d56d6c21083501d708420d4eb6c2108356b5b08420d56d6ca10835
noncomputable def c4383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939993133) c4383tll c4383tlr
noncomputable def c4383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x758e506bb3adb0841b0c075c2106bb000f083964c003ca0e59301d72841aec075800048f6b5a000123c00000643825b5a01ca0d5ad6807283500010710e080038003593
noncomputable def c4383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a000db2dad680036cb3ada01c9b0d6d680726c36b5a01c9b0ceb68e506c35b5a3941b0d6d6ca106c36b5b0841b0ceb6ca106c36b5b2841b0dad68e506c3
noncomputable def c4383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569477166787) c4383trl c4383trr
noncomputable def c4383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011062614069) c4383tl c4383tr
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe439425084210941d08380018000), (unpackWindows 6 3 5 0x1ad6adad3ada03ac0038000), c4383t⟩
theorem c4383tll_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tll.values = true := by
  decide +kernel
theorem c4383tlr_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tlr.values = true := by
  decide +kernel
theorem c4383tl_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939993133) c4383tll c4383tlr (by decide +kernel) c4383tll_closed c4383tlr_closed
theorem c4383trl_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383trl.values = true := by
  decide +kernel
theorem c4383trr_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383trr.values = true := by
  decide +kernel
theorem c4383tr_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569477166787) c4383trl c4383trr (by decide +kernel) c4383trl_closed c4383trr_closed
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 2) c4383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011062614069) c4383tl c4383tr (by decide +kernel) c4383tl_closed c4383tr_closed
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 14984707217
noncomputable def c4384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf33c3bf320c3bf0e0cc8ccdf3340c100c3c30c304f32
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4384t⟩
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  decide +kernel
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 14987907217
noncomputable def c4385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c4385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330fcf0ec3c830ecc3bf0e
noncomputable def c4385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4385tl c4385tr
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4385t⟩
theorem c4385tl_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385tl.values = true := by
  decide +kernel
theorem c4385tr_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385tr.values = true := by
  decide +kernel
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4385tl c4385tr (by decide +kernel) c4385tl_closed c4385tr_closed
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 14991107217
noncomputable def c4386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c4386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330fc0f3cc38f0efc3b0f3
noncomputable def c4386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4386tl c4386tr
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4386t⟩
theorem c4386tl_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tl.values = true := by
  decide +kernel
theorem c4386tr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tr.values = true := by
  decide +kernel
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4386tl c4386tr (by decide +kernel) c4386tl_closed c4386tr_closed
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 15000707217
noncomputable def c4387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c5b49525140758003b256c5a000ec94076d2549450000000c804000525471d00000000600eb480001808b5200006000000ed471d
noncomputable def c4387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3da92a36000f2a4a8d8ed8ca92a368b632a4a8d80005a8e3826c5a3b52514000006438200012a38e080038076a2e
noncomputable def c4387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31825152325) c4387tll c4387tlr
noncomputable def c4387trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8b634951b2c003d2546bb000e3b51aeced8d2546cb01d6000123db16800048f8b636a4a8d8ed88076a368b6201da8d80038003593
noncomputable def c4387trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d880036db01da01da34db1680768d33b62000db6c076da928d38b623b51b2c076ca928d36c5b2a4a34db16da928d3
noncomputable def c4387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020204500683) c4387trl c4387trr
noncomputable def c4387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020283922998) c4387tl c4387tr
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5254b5252a480018000), (unpackWindows 7 3 5 0x116c4ed8b62d01da03ac0038000), c4387t⟩
theorem c4387tll_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387tll.values = true := by
  decide +kernel
theorem c4387tlr_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387tlr.values = true := by
  decide +kernel
theorem c4387tl_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31825152325) c4387tll c4387tlr (by decide +kernel) c4387tll_closed c4387tlr_closed
theorem c4387trl_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387trl.values = true := by
  decide +kernel
theorem c4387trr_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387trr.values = true := by
  decide +kernel
theorem c4387tr_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020204500683) c4387trl c4387trr (by decide +kernel) c4387trl_closed c4387trr_closed
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 2) c4387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020283922998) c4387tl c4387tr (by decide +kernel) c4387tl_closed c4387tr_closed
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 15003907217
noncomputable def c4388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4a5271e00003a49c78000006438200012938e08000524e3820000000c8040758003a2500000000600eb480001808b5200006023168003a25
noncomputable def c4388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c63494a518003d25294601e3494a518f18d25294601e3294a518f18ca529463c6201d24da3188074936000f294a51a318ca52946
noncomputable def c4388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940001582) c4388tll c4388tlr
noncomputable def c4388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf18ca528cb8c63294a32c003d2528bb000e3a4a2ec078ca528cb8c5a000123c00380035933c623a4a51a3188e9294601d6000123c003ca528bb
noncomputable def c4388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c62000db4cf1880748cb8c6201d232cf1880036d33c623a4a32e3188e928cb3c63494a32e318d2528cb01e23a4a32c07880748cb
noncomputable def c4388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32432793803) c4388trl c4388trr
noncomputable def c4388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32361752902) c4388tl c4388tr
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3a0e92a4a529480018000), (unpackWindows 7 3 5 0x118c4f1880f18c5a03ac0038000), c4388t⟩
theorem c4388tll_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tll.values = true := by
  decide +kernel
theorem c4388tlr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tlr.values = true := by
  decide +kernel
theorem c4388tl_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940001582) c4388tll c4388tlr (by decide +kernel) c4388tll_closed c4388tlr_closed
theorem c4388trl_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388trl.values = true := by
  decide +kernel
theorem c4388trr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388trr.values = true := by
  decide +kernel
theorem c4388tr_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32432793803) c4388trl c4388trr (by decide +kernel) c4388trl_closed c4388trr_closed
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 2) c4388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32361752902) c4388tl c4388tr (by decide +kernel) c4388tl_closed c4388tr_closed
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 15007107217
noncomputable def c4389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd03337f3f0fffc000c10fcc3f0f0000c3f0300ccc3fcf0
noncomputable def c4389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcf03f030fcf33f0fc3830f33ff3403320cc383cf3
noncomputable def c4389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4389tl c4389tr
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4389t⟩
theorem c4389tl_closed : every (GhostNGram.checkLocal c4389M c4389S 2) c4389tl.values = true := by
  decide +kernel
theorem c4389tr_closed : every (GhostNGram.checkLocal c4389M c4389S 2) c4389tr.values = true := by
  decide +kernel
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 2) c4389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4389tl c4389tr (by decide +kernel) c4389tl_closed c4389tr_closed
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 15016707217
noncomputable def c4390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fcf3e0cc833efcfbcc133340c100c3c303307ccd
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4390t⟩
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  decide +kernel
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 15019907217
noncomputable def c4391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fcf3ef3c833efcfbccd0cc80c100c3c303334cf2
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4391t⟩
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  decide +kernel
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 15023107217
noncomputable def c4392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc3f3cfbf3e33cfccd0cc80c100c3c30333433e
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4392t⟩
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  decide +kernel
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 15032707217
noncomputable def c4393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccdfffc000c13c337fcf0000c3f030fc3c3f3f0
noncomputable def c4393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0f3ccf03f3ccfc3f3e3ff3403320ccf830f3
noncomputable def c4393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4393tl c4393tr
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4393t⟩
theorem c4393tl_closed : every (GhostNGram.checkLocal c4393M c4393S 2) c4393tl.values = true := by
  decide +kernel
theorem c4393tr_closed : every (GhostNGram.checkLocal c4393M c4393S 2) c4393tr.values = true := by
  decide +kernel
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 2) c4393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4393tl c4393tr (by decide +kernel) c4393tl_closed c4393tr_closed
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
