import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c114M : Machine 4 := unpackMachine4 20766567227
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c300c00003000cc030c0
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0ce0cc4f3103c8303
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 22046567227
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3303c0c0c3303c0000000300003000300c0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43ccc000c4f30c0c030f00c30c3030cc
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c800f20c3c800f13c0c4c3313ccc40cf1
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0cc3000fc03030033830ce0f33800c3
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 414567227
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33830330c4f3103c8c0c3c333000003000c300031
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 478567227
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33830330c4f3103c8c0c3c333000003000c300031
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 542575227
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030f00c30030000030003003300
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f2033800d00c4c313cc4032
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 542583227
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c330c0303330000030003000f00
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f2033800d30c43313cc4032
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 542591227
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cc80f2033830d30c4f310034032
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 542599227
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c330c0303330000030003000f00
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0ce000c03230c4f3100340f2
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 542615227
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f2033800d30c4f3100c8f0cc300c0ccc00000c000c003c00031
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 542623227
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f2033800d30c4f3100c8f0cc300c0ccc00000c000c003c00031
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 542631227
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f2033800d30c4f3100c8f0cc300c0ccc00000c000c003c00031
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 542639227
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c330c0303330000030003000f00
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0ce000c03230c4f3100340f2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 542655227
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f2033803d30c4f3100c8f0cc300c0ccc00000c000c003c00031
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 542663227
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f2033803d30c4f3100c8f0cc300c0ccc00000c000c003c00031
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 542679227
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c3c30031cc00f00000300030030c0
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000cc030c0c00e00f403203c80ce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 542695227
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f2033803d30c43313cc4032
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 542711227
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f2033803d30c4f3100c8f0cc300c0ccc00000c000c003c00031
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 542719227
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303c80ce0c0c0323cc403d0cf4332
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 606567227
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0c0f230c4f310338c0c3c333000003000c300031
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 734575227
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338f3130c43310c34f0c3300c0c0300000c003300c300031
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 734591227
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc30d03c80ce303003100030003300c31
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 734599227
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc30d03c80ce303003100030003300c31
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 734615227
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383330c34c313cc40f23c30cc030333000003000c300031
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 734623227
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383330c34c313cc40f23c30cc030333000003000c300031
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 734631227
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f2033830d30c4f310034032
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 734639227
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce00cc30d30c4f3100340f2
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 734655227
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33d03c80ce303003100030003300c31
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 734663227
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3833303c8ff10cf40ce30c4c0c00c4cc000030003f00cf1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 734695227
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338f3130c43310cf4f0c3300c0c0300000c003300c300031
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 734711227
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383330cf4c313cc40f23c30cc030333000003000c300031
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 734719227
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303383330cf4c313cc40f23c30cc030333000003000c300031
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 798567227
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0cccff103c80ce00c4c3100030003030cf1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 2142567227
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c313c33f0c00c70c0303330000030000303c0c
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce0ccc30f33c80ce3cc7f3103c8cce
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 3422567227
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3c80f130c7c31c3c40313333ccc3030000c00300cf033031
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff33ccccf330c3fccec338cceffc83f2cfc8ff20338333
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 4702567227
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f0c40f2c3c8031c0c4c0c0003000f030c31
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff330c3f30f0ccf333c338ccef338f33
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 8542567227
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31f030f0cfc330c000303000003000cc00c0c
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce0ccc30f33c80ce3cc7f3103c8cce
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9822567227
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3f033c3000c030f00c33003cc0000000c000f0000c300
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33300c3c30f20033830ce0f0c4fc310c0c4f031030c400f2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 16222567227
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc333cccc030c0c00030000033c0c
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcf13fc7ff130c7c31ff30031c0c4cf1
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383ceffc80ce33cbcf23fcb0ce
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33ff38333cccff33
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 17502567227
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c31f0c7c0c00030003030031
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffccef3c80ce3338333
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 21342567227
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc430310cc30300c3c030f30c33303c0c003303c00000000c00030303ccc0
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33300cfc0cce0033830ce0f33830f2033c8f33100cc43331003c83cf2
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 22622567227
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc3cc3030cc3c030c00c0c030c30cc330300c0f0300c000000030000f0003ccc0
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f3380333003383cf200fc830ce003c8f331033c4f031300c4303130cc430f2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 23902567227
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c4f0cfc30031c300c0c0003000cc03c0c
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3330cfcf3f0338ccefcc40f233cbcce
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 25182567227
noncomputable def c156tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3003c0cf0330000030000c000c0
noncomputable def c156tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c033330c3033c0c0c30f0c
noncomputable def c156tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c156tlll c156tllr
noncomputable def c156tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333130c7c310cc40310f333ccff33031
noncomputable def c156tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038ff2ffc8cf2fcc40f2c3cbcf2
noncomputable def c156tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c156tlrl c156tlrr
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c156tll c156tlr
noncomputable def c156trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f338fceff3b0ce3c3bf0e0338cce
noncomputable def c156trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcf0f33ccff3303cccf3
noncomputable def c156trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c156trll c156trlr
noncomputable def c156trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfcc3fffcc03fc0ffc3f
noncomputable def c156trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c156trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c156trrl c156trrr
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tlll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlll.values = true := by
  decide +kernel
theorem c156tllr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tllr.values = true := by
  decide +kernel
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c156tlll c156tllr (by decide +kernel) c156tlll_closed c156tllr_closed
theorem c156tlrl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlrl.values = true := by
  decide +kernel
theorem c156tlrr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlrr.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c156tlrl c156tlrr (by decide +kernel) c156tlrl_closed c156tlrr_closed
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trll.values = true := by
  decide +kernel
theorem c156trlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trlr.values = true := by
  decide +kernel
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c156trll c156trlr (by decide +kernel) c156trll_closed c156trlr_closed
theorem c156trrl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trrl.values = true := by
  decide +kernel
theorem c156trrr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trrr.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c156trrl c156trrr (by decide +kernel) c156trrl_closed c156trrr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 3486567227
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313333ccc00c4c0c0003000c033c0c
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c80f2f0c40f1c3c70f2
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfcce0ccf0ce3fcbff20338cce
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0ffccccf3f3cc30f
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 8606567227
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0ce0ccccf300c4c31000300030300f2
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 21406567227
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33303c0c0033030cc0f000300c000003000030000c0c0
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313cc3030cc0f330c30c30030300c3c030330c
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c800f20c3c80cf230cc433310c0c4f03100cc4f331
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f0f3ccf03f00cfc03330c3380cce0f33830f3
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 1054567227
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383333cc4c310cc40f23c330c0303330000030000300031
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2398567227
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3300c0c0f03000cc0f000000c00000300003000300c0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0cc30f30c0c330f00cf3300c00c0c030c30c
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20ccc4f331033c40331300c430313c0c4c331
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033383cce00ccc00ce033c83cf200fc830ce
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 3678567227
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc430cc0f330c30c0c030f00c3cc33ccc0f03030cc0f00000000c0000c000c0300c00c
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0f3380333003383cf200fc830ce003c800f1033c4c3310c0c4f0313ccc430f2
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 4958567227
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc030303c0c0c3303c0000000300003000300c0
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330f30c0c330c30c30030300c3c030330c
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f23ccc40cf1003c8c331300c430313c0c43331
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3cce00ccc30ce0f3c803f2003380cce
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 8798567227
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc300f0c00cc00f30030300f00000c00000030000300030c00
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30cc0c0f030fc0c30030300cf03030cc0f3300f00c
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196800) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4cc310f0c4fc31300c430310c3303ccc000c4f031
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30ce0f33803330f3c803f2033c400f20c3c800ce
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196800) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 10078567227
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c300c0303cc00c0c00c300f00030c0000003000030000cc00
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc303c0c3f030c30c0c030f00cc3303ccc030030cc0c
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245952) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4cc310f0c4fc310c0c4f0310f3300031300c40c31
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30ce0f33803330f3c803f2033c400f20c3c800ce
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245952) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 12638567227
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c300c0303cc00c0c00c300f00030c0000003000030000cc00
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc303c0c3f030c30c0c030f00cc3303ccc030030cc0c
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245952) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331003c43c313f0c4c3310c0c4f0310f3300031300c4cc31
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c3cce030cc033300fc800ce003c830f20f3c830ce
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245952) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 16478567227
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f030cc0f330303c0f000300c000003000030003c0c0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313fc3030cc0f330f30c0c030f00c30c30cf0c
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c830f1033c43cf13ccc4cf310c0c4f03130cc4ff31
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00f38033303ccc30ce0f3c803f2003383cce
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0x3c3300), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 17758567227
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc3cc3030cc3c030c00c0c030c30cc330300c0f0300c000000030000f0003ccc0
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f3380333003383cf200fc830ce003c8f331033c4f031300c4303130cc430f2
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 21598567227
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc030303c0c003303c0000000300003000300c0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0cc30f30c0c330f00cf3300c00c0c030c30c
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20ccc4f331033c40331300c430313c0c4c331
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f033383cce00ccc00ce033c83cf200fc830ce
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 22878567227
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc3cc3030cc3c030c00c0c030c30cc330300c0f0300c000000030000f0003ccc0
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f3380333003383cf200fc830ce003c8f331033c4f031300c4303130cc430f2
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 24158567227
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc030303c0c0c3303c0000000300003000300c0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330f30c0c330c30c30030300c3c030330c
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f23ccc40cf1003c8c331300c430313c0c43331
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cce00ccc30ce0f3c803f2003380cce
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1182567227
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33833330c4f3103c8c0c3c333000003000c300031
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1246567227
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f303c8c313cc40ce3c333c030333000003000c300031
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1064199227
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c313f00c0c3c30cc00f033000003000c3033c0
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3cccc0f3c3cc0f203f830d3cc4c0d3c37033
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 7720239227
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f203f803100030003030c31
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 9000239227
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f203f803100030003030c31
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 16680239227
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe00fcc0d30c80f230300310003000f000c31
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 20520239227
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f203f8c0d0cc4f313c340313030f0c0300000c003300c300c31
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 7720319227
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03c80fe30f4c313cc4f3d3c330c030303000003000cc00031
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 9000319227
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03c80fe30f43313cc4f3d00c4c0c3c333000003000c300c31
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 20520319227
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f203f8c3d30c43313cc4f3d
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 21800319227
noncomputable def c182tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3126800872c3b9a88ddcb0ee6800872c7624000108258900004206b9a0021cb0003de37714735c00010800038002714000000004000770000408000e88ddc524d70000420
noncomputable def c182tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aec5e37944c4b178de51312c22379443bb088de511aec22379443bb178de510eec00089446bb00022511ae6de3772cc49a88ddcb0ee6de3772cc49b78ddcb312c0008944
noncomputable def c182tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848616646444) c182tlll c182tllr
noncomputable def c182tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e37281002a00222b4000000228176251bc717258946f1c5c000088dca0407746f1c5c735d1bc7171d890111c5c735c04471724d70111c5c962404471724d746f1c5c
noncomputable def c182tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe00216e4ee680085b93bab78de2b5aeade378adc4ab78de2b5aeaa2378adc4aa88de2b400aa2378ad6baa00222b712a80088ad3baa88de2b400ade378ad
noncomputable def c182tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025020823725) c182tlrl c182tlrr
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944940636) c182tll c182tlr
noncomputable def c182trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x312c00085c93bb088dd724eec00085c96b9b78dd6e7126de375b96bb00021727126a2375b9000f78dd6e4ee6a2375b9c49a00216e4003a2375b96b9a88dd6e4ee6de375b9
noncomputable def c182trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d89010bab69624042ead9cd7010bab600011baea78077010bab6935c042ead8000004538200011b94e09aec5e375c9c4b088dd724eec5e375c9c4b178dd724000010ba9e
noncomputable def c182trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1850093041097) c182trll c182trlr
noncomputable def c182trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24d746eb6e276251badb8807746eb6e27624042db8a589010b6e2735d1badb88077010b6e2735c042db89d8946ebab6735d1baeada4d746ebab696251baeada4d7010b6e2
noncomputable def c182trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76251bc6f5e58946f1bd701dd1bc6f5dcd746f1bd7935d1bc6f5dd890111bd796240446f5dcd70111bd700000446f5c0770111bd7935c0446f5c00046f1bd7
noncomputable def c182trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579470661346) c182trrl c182trrr
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32018184886) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848580801977) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178dd11bc6f1022200200010000), (unpackWindows 13 3 5 0x62586bb077625893b12935ce6b8077624d6b9a77340038000), c182t⟩
theorem c182tlll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlll.values = true := by
  decide +kernel
theorem c182tllr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tllr.values = true := by
  decide +kernel
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848616646444) c182tlll c182tllr (by decide +kernel) c182tlll_closed c182tllr_closed
theorem c182tlrl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlrl.values = true := by
  decide +kernel
theorem c182tlrr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlrr.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025020823725) c182tlrl c182tlrr (by decide +kernel) c182tlrl_closed c182tlrr_closed
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944940636) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trll.values = true := by
  decide +kernel
theorem c182trlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trlr.values = true := by
  decide +kernel
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1850093041097) c182trll c182trlr (by decide +kernel) c182trll_closed c182trlr_closed
theorem c182trrl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trrl.values = true := by
  decide +kernel
theorem c182trrr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trrr.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579470661346) c182trrl c182trrr (by decide +kernel) c182trrl_closed c182trrr_closed
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32018184886) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848580801977) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1323439227
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c0c0003000f000031
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fe03c8c3ef0f8cfe
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 2603439227
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df03703130c7c313033c0c0003000f000031
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccfef3f800f30fbc3e03c8cf2f3c80fe
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 7723439227
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403130c7c310030c0c0003000f003c0c
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe003cc0ff0f80fef0c80f230f8cfe
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 15403439227
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c0c0003000f000031
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f803f30fc0fe03c8c3ef0f8cfe
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 16683439227
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc313037c0d30300310003000f000c31
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f803f30fc0fe03c8c3ef0f8cfe
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 20523439227
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f8303f003c8f00d3c0c8303e000c4300c00333f00000000c000000303031
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 23083439227
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c0c0003000f000031
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f803f30fc0fe03c8c3ef0f8cfe
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1323519227
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7c32f0c703130c4c3df03300c3033c0000030000030031
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf33fbcfec33fc3e03fbcf2c3c8cf230fb0fe
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 3883519227
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f2f0f7c3130f4c32c0c7c0c00c7c0000030003030c31
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033ccfef3fb0cf03f8c3ef0f803e33cbcf2c0fb0fe
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 7723519227
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0fc000c0c3003000003000f003300
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c7c310cc7f0cf03030c3c30031
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efcc80f2f3cbf3d30f7c3d3cf7c32
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccfe3cfbf3e03fbcfe
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 10283519227
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8f032fc0c8f03d3c0c7f031fc0f400313c033f00cfc000000030003c0000c0303031
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c30cf3c33cf0fe003f830fefc3f8f33e00cf8333e3c0f8f0f2fc3c8303efc0fbf33e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 14123519227
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d3033c0c0003000f000031
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3f80ff33fc0fe03c8c3ef0f8cfe
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 15403519227
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c3130f4c0c0003000f000031
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3f80ff33fc0fe03c8c3ef0f8cfe
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 16683519227
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c3130f4c0c0003000f000031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3f80ff33fc0fe03c8c3ef0f8cfe
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 20523519227
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff0c0f800fe3c0c830313c0f400f200f30300c00333f00000000c000000300031
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 23083519227
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030cccf33300c0003000f000c0c
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cbc3d30c7c3130f7c32
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3fbff20fcb3f23fc8c3e
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 3886695227
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc300cc0f3033003c00c0000030000c000c0
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c313333ccc00c7f0c033330cf03030c3c330cc
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb332ccf4f3dfcf403dc0f4f310cc7331fcc433d
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcfe303fc0f03fb0fec3c8cf2f3c8cfe
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 9006631227
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe303c00d00c80f2303003100030003000c31
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 11950567227
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe000c00f00c4c31000300030300f2
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 12014567227
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe000c00f00c4c31000300030300f2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 12590567227
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c300c00003000cc030c0
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303c0fe0cc4f3103c8033
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 12654567227
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0310c0c4f00c0c3300031f0000c00c00003000030000300c
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c00330003c300f00fc800fe003c400f20c3c830fe
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 14126719227
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3d03c80fe30300310003000f000c31
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 16686639227
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c0c0003000f000031
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfef0c80f203fbcfe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 16686695227
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31f3330cc3330031f03300c3033c00000300000300cc
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe03fb0fef3fb0f233cbc3230f7c3d03cbcf2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 16686703227
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef7dfbb8347bdf7eee0d28f80000420851e00220d0077dfbb834a5280001020003800281400000000403335800010001e00001020003dfbb814
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x380086c1851e0021b040005fbb2810666000aeb69998002bad3c28015e9d1f0a0057a7401e02bf69b0ef80afda6c7be02bf69b00000002281
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287606966876) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x776538200000437278f0a0afdde57c282bf779400000453823be17eedb45ef85fbb6d18532015fb3614a00086d101e17eedb440000afdde5
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc80089b7853200226ddef7f76d7c23c280435f49f0a010d7d2000fddb5f08077f76d7c2a6660001688f0a010dcbe7c2804372f8ef7f76d7c2
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 109924320674) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3355803341) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x57edfbb00ae00200010000), (unpackWindows 16 3 5 0x8532006614a3e143c294ccc199bdf03be003c2147bdef3bde03bc0038000), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287606966876) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 109924320674) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3355803341) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 21806631227
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0f203f8c3f03340323cc400d0c34332
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 24558567227
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0cc3f00c4c31000300030300f2
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 24750567227
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c0303330000030000c030c0
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0fe30c4f3103c83c3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 24814567227
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c330c00003000cc033c0
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0fe0cc4f3103c83c3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 25198567227
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe03c80fe33f803100030003030c31
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 25390567227
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31cf00c0c3c330c00003000cc003c0
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0fe0cc4f3103c83f3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 25454567227
noncomputable def c215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25a7800a93401e51ae74934f90000528d73800014a0003d729914000000004000790000508000e000a4500792ab9d24
noncomputable def c215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25ae5731e54d7391ae75125ae000ae54e6b8002b9535ce2ab9d44969f5cc64d39a7d731934d3e4aae75134f946b9d44
noncomputable def c215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3961973156148) c215tlll c215tllr
noncomputable def c215tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800a6c9e73598d7990000000228100015ca4a04f2d6635e643cb40557991f2d0155e64e7340557991f2d6635e64
noncomputable def c215tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe6b95cc5bc79ae000a6f196b95cc5bc79a7d7316c9e69e0029b24003d7316c9969f5cc5b265ae000a6f1
noncomputable def c215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2587583620809) c215tlrl c215tlrr
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963809373780) c215tll c215tlr
noncomputable def c215trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39cd662dbbee7340536ef8f2d662dbbe7cb598b6ef8f2d014dbbe00019494e08000014db9e000198b6e79f2d014dbbe
noncomputable def c215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e002aadc0002ab948300011ae520df2d662d7f27cb40535fcb9cd014d7f23cb598b5fcb9cd662d7f2
noncomputable def c215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042873112562) c215trll c215trlr
noncomputable def c215trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6635cdf3cb4055737df2d0155cdfe734055737f9abd731ab7e6ae002aadc00bd731ab796af5cc6adc0000155cdf
noncomputable def c215trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7391ae63ac07946b98ebd3e51ae63af4f92ab98eb7cb598d737f9cd6635cdf01e4aae63af5ce2ab98eb
noncomputable def c215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042978921695) c215trrl c215trrr
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588657363639) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46b9557398d40aad73100155ca40010000), (unpackWindows 12 3 5 0xd739cd725ae739a7cb4796b4f900f2e69f2d3c0038000), c215t⟩
theorem c215tlll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlll.values = true := by
  decide +kernel
theorem c215tllr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tllr.values = true := by
  decide +kernel
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3961973156148) c215tlll c215tllr (by decide +kernel) c215tlll_closed c215tllr_closed
theorem c215tlrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrl.values = true := by
  decide +kernel
theorem c215tlrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrr.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2587583620809) c215tlrl c215tlrr (by decide +kernel) c215tlrl_closed c215tlrr_closed
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963809373780) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trll.values = true := by
  decide +kernel
theorem c215trlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trlr.values = true := by
  decide +kernel
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042873112562) c215trll c215trlr (by decide +kernel) c215trll_closed c215trlr_closed
theorem c215trrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrl.values = true := by
  decide +kernel
theorem c215trrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrr.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042978921695) c215trrl c215trrr (by decide +kernel) c215trrl_closed c215trrr_closed
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588657363639) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 52967227
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c80fe0cc403130c4f3130303c0cf033000003000c300f0c
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
