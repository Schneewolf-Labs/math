import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c570M : Machine 4 := unpackMachine4 571519267
noncomputable def c570tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc30330cccc30f30ccc030f00c0000330000c033f00c
noncomputable def c570tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff30f3ccfcf303fcc3f333fccc3c333f0cc0f33033cc
noncomputable def c570tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c570tlll c570tllr
noncomputable def c570tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c8c0f2f03c830f2300cbc032000c4c03df00f400f2
noncomputable def c570tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8fcf2ff3c803f2f33c83cf2fc3c80cf2333cb3cf2
noncomputable def c570tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c570tlrl c570tlrr
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c570tll c570tlr
noncomputable def c570trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfbfff2300fbc03e0ffcb3ff23cfcbf3f203fc8fff2
noncomputable def c570trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fbc0fe033f8ccfe3ccfbf33ef0cf8333ecccf8c0fe
noncomputable def c570trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c570trll c570trlr
noncomputable def c570trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff833feccff8f3fe00ff8c3fecf3f8fcfeff3fbc3fe
noncomputable def c570trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30c30c3cc30cf0c3cfff8fffe33ffbcffe0fffbfffe
noncomputable def c570trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c570trrl c570trrr
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c570t⟩
theorem c570tlll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlll.values = true := by
  decide +kernel
theorem c570tllr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tllr.values = true := by
  decide +kernel
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c570tlll c570tllr (by decide +kernel) c570tlll_closed c570tllr_closed
theorem c570tlrl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlrl.values = true := by
  decide +kernel
theorem c570tlrr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlrr.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c570tlrl c570tlrr (by decide +kernel) c570tlrl_closed c570tlrr_closed
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trll.values = true := by
  decide +kernel
theorem c570trlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trlr.values = true := by
  decide +kernel
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c570trll c570trlr (by decide +kernel) c570trll_closed c570trlr_closed
theorem c570trrl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trrl.values = true := by
  decide +kernel
theorem c570trrr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trrr.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c570trrl c570trrr (by decide +kernel) c570trrl_closed c570trrr_closed
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 574719267
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c0cc3003c8c03200cc8033e300f4300c000c430c00000330000f300033d
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1857919267
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e4800284c3ba8014ecc16ea0053b303b92000a130003800271400000000400ee480001004c12000040000a0053b30
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeb70a76cd17260000a6940000a76cd101dc29db344000000228101d629d9d90eb58a767645ad629d9d9007700029a5
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950495076) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7700534da01d73b656e8eb5ced95ba5ad73b656e9c98000048a00000114e080004ed938201dc0001228003ced95ba
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b92014d90c003805363b3b92014d90ceb70a6ca275adc014d3680000a6ca1f01dc29b289d6b70a6ca27
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011196703962) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560963149009) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x14ec014c0010000), (unpackWindows 11 3 5 0xe4c16b71d6e01dcb5aceb580eb5b9277240038000), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950495076) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011196703962) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560963149009) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 4417919267
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0cfc300313300c0c0000c003c03c0c
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb33203cb0f200cb032c0f433dccf4332
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf03fc0c0c3f00c303000f003300f303
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0ff30c00fc03fc0f
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 8257919267
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc73cc00c0303c0ccf00333000000330000300330c0
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f003c830c30f30ccc32330f4c33d300c8c332
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 9537919267
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f0300031ccc0330c0000033000cf0033cc0
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f003c830c30f30ccc32330f4c33d300c8c332
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 10817919267
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3d330f400310c0303c0c300f73300cc3033c000000330000cc033cc0
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30c030f00c0c00c30c30c00f20000ccc32300c80c3230cc80c03
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 14657919267
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2fcf7032ccc833dccf4c3d00f703df0f4f3d
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc33c0ff03030fc030c0f003f3c8003300f303
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffcfc0ffc3fc33fccfcc3f00ff03ff0fcf3f
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 17217919267
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c8c03df00f4c0323c033f00c0000330000c0300031
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f0c30cf0c30c3c8f0f2fc3cbf0c3
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 21057919267
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c033003cc0cf3033300000033000cf00330c0
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f40331300f7330c0f0333c0c0cc300031
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303c80cf2333c8c33230cf4c032330c800f2
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff3cc300cfc0cc300c0c30c3cc30c3cc3
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 23617919267
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4d95382c5e0000a694000004538200000008a04eb58a6cc545ad629b315007700029a5000e29b3150f8b800284c5e2e000a132f04800010000000000400ee48000100000e0009c500758a6cc54
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16bc0a6cadf01f029b2b7cebc0a6cadf3e2e014d90c0000a6ca9f000e014d8ed78b80536433ad73655788003cd955e201d73655788ebc0053bb2c5e0000122807c0053bb25af0014eec96b5cd955e2
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820426) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629b00010000), (unpackWindows 12 3 5 0x5af075e007c2f173e2f8bc00772d6b3ad603ac0038000), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820426) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 705919267
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f7c0c0000c003030031
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfcf203cb0f233c80f3
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 8449919267
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c33cf03d300c800f200c3000310000330000c030c03d
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 9729919267
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf4f33d00cf4c03d3c0f4c33d000c4330cccc30300c000033000cc0300331
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33f3ccfcc33f3cf30c33c0ccf033cc30f3cc3cc0cf2003c8c0f2333c83cf3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 837119267
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4032f0c703130c403df03300c3030c0000030000030031
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccccef33b0f30338c0ef038cf203cb0f2f3cb0ce
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 840319267
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc0ec3c8cf2f3cbc0e
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 843519267
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc0ec3c8cf2f3cbc0e
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 853119267
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d00c8031c0c403dc030c0c0000c000033c0c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f3c8c0e03cb0f233cbc0e
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 859519267
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f33c03800f300038c032003c8300e300f40031000f730000000030000c0300032
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 885119267
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0f3033cc00c03330c00000330000c3000cc0
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc73ccc000c40cccccc3030cccc3303ccc
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e033c8ccf2300f800f200cf4c33d300c8c0f2
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cc0cf30f3cc30f330cf8333e3ccfb30f3
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 891519267
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c003030ccc
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c80f200f703dc0cb0f2
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3e3fcbff2c0fbc3e
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfffe0ffb3fe3ff80f3
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 4737919267
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c3c8cf2f3cb0f3
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 8577919267
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d00c8031c0c403dc030c0c0000c000033c0c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0ff3c80f303cb0f233cb0f3
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1029119267
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1c49c6d1792341d22c26d160f0000009b4581c0001db45e48d0749c6d1792349142c00000800b896000008080000000000800748b000002003d22c00000800000700009214
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2cf4800026cb522d809b45e90000000002140401d200009b2d2d890000251b122cf000212841d22c009b8911c48b0026e24401890000251b0001809b45e90
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497576419022908) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d245e35c2e49c49178d70b801d200000b0a6245000002c28b3d200000b227122db45e358400000021470248b880008856400006d178d611d22db45e3584000045e34702
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2d890009b454c00070026d14b48b3c009b452c06240026d15349c4826d12de8748b00884f8a48b60009b911922e20000966e0074826d12de9c48b00884f8a
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 103081763910) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432193969101613) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x6d178009b09b440008000080000), (unpackWindows 16 3 6 0x2d890062448b89c49c1d27122d800061891449c48b3d20074922cf7122c748b0001c0000), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497576419022908) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 103081763910) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432193969101613) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1032319267
noncomputable def c594tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7665394140000027d3707000077c9094140001d7942505000075e53941400000e7c9080000003979420000000000008023507000002001d43400000800000700009414
noncomputable def c594tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1436609994e7000750e66539c0d9a309994e503668ce6653940000009994e703668ce66550b001d439f4dc343668c000050b0d9a33979542c3668c266550b0000739794e50
noncomputable def c594tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128701193250340) c594tlll c594tllr
noncomputable def c594tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x5e539f1d0075000027cd40000665385013666800002c2668d400009f1d000000002140400007c9085011d43653979a50750d002666941d43653999a5000005e508501
noncomputable def c594tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x23528000099658d4a1794e65940007665391518d4a1794e657635286653995d1d481794e5d140020665397453666826652ce4d99a39994b3900081794e5d14752066539745
noncomputable def c594tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 239256412441401) c594tlrl c594tlrr
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355580509478028) c594tll c594tlr
noncomputable def c594trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x942147020000253851c0a68d4000007020000000851c0800002421470251ca1994e65f5436666539f8d01ca0000265f667280000997d51ca1794e65f4750d66539199
noncomputable def c594trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x751c94e7e84e50d99794e697801d439994d3a00070009fa138d99c0027e84e00752539180d801d439794d3a00750e7c9342801d439794d0a000025391807801d409994d3a
noncomputable def c594trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2010044697866) c594trll c594trlr
noncomputable def c594trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x268d4002668969a3525399a25943665e539a7e50d99994e69fa68d494e5e89650d98000b8da943665e52e36a50d980002699943665e539a6650d99994e699943666652e36a
noncomputable def c594trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d4725399968c001c002665a3366700099968e68d494e665a3007525397960c750d94e7d39b0001c009f4d4cd9a30027d353000025397960e68d4002665a3
noncomputable def c594trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2498218243) c594trrl c594trrr
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355582059190878) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 621397585140069) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xe66509994e5e594e7c009f94e64009994e5d994e5e538e7c95e509f242000080000), (unpackWindows 10 3 6 0x50d98d9a336670751c0007268d400750750d0001c0000), c594t⟩
theorem c594tlll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlll.values = true := by
  decide +kernel
theorem c594tllr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tllr.values = true := by
  decide +kernel
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128701193250340) c594tlll c594tllr (by decide +kernel) c594tlll_closed c594tllr_closed
theorem c594tlrl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlrl.values = true := by
  decide +kernel
theorem c594tlrr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlrr.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 239256412441401) c594tlrl c594tlrr (by decide +kernel) c594tlrl_closed c594tlrr_closed
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355580509478028) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trll.values = true := by
  decide +kernel
theorem c594trlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trlr.values = true := by
  decide +kernel
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2010044697866) c594trll c594trlr (by decide +kernel) c594trll_closed c594trlr_closed
theorem c594trrl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trrl.values = true := by
  decide +kernel
theorem c594trrr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trrr.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2498218243) c594trrl c594trrr (by decide +kernel) c594trrl_closed c594trrr_closed
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355582059190878) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 621397585140069) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1035519267
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe493b55f9b3d24ed57e6cf492015f9b0f048057e6ce492015f9b0f04ed57e6c0000abbe870003800281400002bbe873924800010000000000400f048000100f4920000400003df78834
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x785f6aba54f257daae953c90002ba500000008a040780002ba5a7a4000ae97d24aafb57000282bef1e0f04aafb570e4922bed5c3d248afb570e492abed5c000a2afbc78
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032011625840) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8278000a57a49e000295e0028015fcf93c92afb4aaa7a4abed2a800a6d57f3e4f242bed2a93c9000048aa7a400012280006f0d38200017de1b44000004538201e0000122a9e90afb4aa
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x249e6d57dcb053db55f72c14f0057dcb8278015f72e49e0057dcb8279b55f72c0782afb4e2000e015df0c14f5f6a95e82797daa57a49e5f6a95e01e02bed388003ed577c3
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89925888350) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2880144059301) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x55f62beefbc6d5700af7da80010000), (unpackWindows 12 3 5 0x53d24f209e0014a7a49e480787a49e49278240038000), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032011625840) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89925888350) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2880144059301) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1045119267
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc000c73cc00c0303c0c00c033300000033000cf00330c0
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30f3cc00f2003380cce300c8cc32300f4cc3d30cf4c332
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 1048319267
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad68afa82c000e2bea0b00768afa82c3b5a2bea0b0003800281400000000400f048000100cc9200004000000aefa1c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780afa5d101e0000ae961990002ba500002be9745ad80aefa646c32000a5700780aefa643b602bbe9900000002281
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034147604828) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3df4b6c20028015f4f8f0a0057d3e6c28015f4f8078000048a6b602be9744000004538200017d2ce0a199000048a
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c32015df2c00380577c33c32015df2ced80057cea3b5b7d2db09ad6df4b6c201e0015f3a9ad80057cea
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31909525186) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020066244049) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x15f4015c0010000), (unpackWindows 11 3 5 0xd864f0cc3326b6076c007835ad3b5a03b40038000), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034147604828) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31909525186) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020066244049) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1054719267
noncomputable def c598tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30000c00c3033300000033000cf0033f00
noncomputable def c598tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033300c0f03333c00f3033cc000f00300c
noncomputable def c598tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c598tlll c598tllr
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cf4cc3d00cf40f31000c40331300f403cccc3333ccc00333330c0fc333f0c30330c3cc
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c598tll c598tlr
noncomputable def c598trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8cf32300c8cc3230cc800f2
noncomputable def c598trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c38cc0e30c380c0e0003b000e3003b0c0e
noncomputable def c598trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c598trll c598trlr
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cc0cf30f3cc30f300cccc333cc3cc3c330c0cf3033000cf00ce0333b0cce300cf3c33
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c598t⟩
theorem c598tlll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlll.values = true := by
  decide +kernel
theorem c598tllr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllr.values = true := by
  decide +kernel
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c598tlll c598tllr (by decide +kernel) c598tlll_closed c598tllr_closed
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trll.values = true := by
  decide +kernel
theorem c598trlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlr.values = true := by
  decide +kernel
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c598trll c598trlr (by decide +kernel) c598trll_closed c598trlr_closed
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 1061119267
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccc032003c800fe00f3000310000330000c030c03d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 1077119267
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033300c30f0033c0ccf003cc0cf30030c0000033000cc30003c0
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f31cfcc4c3cc000c40f31cc3333cccccc303f0ccfc3003cc
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2300f8c0f2033c8ccf233cf4c03200cf4c33d03cf400f2
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc30f3cc3cc0cf3033fb0cfe33cf800fec03f8ccfe
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1080319267
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4003100fc433f100f3033cc0000330000c0303fcc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccc3fe03ff8cffe03fc800fe300f4c032003c8c0fe
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 1083519267
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c8c03df00f7f3cc0cf30f3cc000c7f0cc0c330f0cc3c0300000cc000300cfc03003cc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cc30f33c3ccc0fef00f800fef03fbf3f20cfc8f3f2fc3c800f20c3c8f0f200fc8c03e
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 1086719267
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ccccf333ccc0fc3330cc00f303fc0cff0003c000003300003f00300c
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc8cff2300c800f2033c8c03d03cf4003133f333fcc03cc4cf3d
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffe33ff8c3fe00ffb03fe03ff80cfec33fb00fe33cf800fe303f8ccfe
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff3ccfcc0ff333fcc03f330fcc3cf3cc3cc0cf3cf3cc33f3
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 1093119267
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5a2abe1730d68aaf85c3c302abe5500768aaf85c3b5a2abe170003bea98146c30000a553125800010000000000400f058000100000e000a05312c0002954
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3602abef861890aafbe101e02abef84ed80aafbe16b602abef840780002aad8624000aab40003ea9281961a2abe170000000228100002abea765890002aad
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2303858505820) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf57ddb08076d5f76c26b6001570fb0d80055c3e862401570fa589000058a01e157d7098078000058a00000114e08000552538286240001628ed80055c3e
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c300155f2f12c00557cb000157d520c00380557c33c300155f2cf0c55f76ca6c3157ddb2a186d5f76c26b5b57ddb0b0d6d5f76c2961b57ddb0b12c55f76ca
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019742222018) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579407502305) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afa8055155efaa40010000), (unpackWindows 17 3 5 0x62586c3078625894312c360d6c0ed800f0961b0c370d6b5ad3b5a03b40038000), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2303858505820) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019742222018) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579407502305) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1096319267
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fd300f43ff1c00f700fd0cfc43fcc000c4300c0000330000cf300ff1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fcc30f333f38c0f330fccc0ce30f3800f2c3ff4c03203fc80fce
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 1099519267
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a040003ea928187322aee1732d68abb85ce65a2aee1725cc8abb85c3b5a2aee170003bea981401da2aee173925800010000000000400f058000100000e000a051ad68abb85c
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e0000162a1c9000058a00000114e0a1c90abbbf197242aeefc40005525382cb602aeefc4ed80abbbf16b602aeefc65c90002aad01e0000aab61c90002aad01e02aeefc79980abbbf1
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 11205277) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcc395ddf32b92e5777cca3c395ddf32a1ccd7776c297335dddb09b0e5777ccacb5b5dddb08ed6d7776c26b5b5dddb08003d7776c201e157d789a1c90055e3e01db5dddb0b996d7776c2
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x330e0055dcbe4b8015772cf0e0055dcb000157d520c00380557c36c38015772dad80055e6ecb6001579b8f0e0aaf956cc38000a55b92e00029563b6001579bb9980055e6e
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1859183978838) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2596576167306) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x2aeeafa8055155efaa40010000), (unpackWindows 20 3 5 0xe4b99871b0e1e1c97330e665c94392e66196c1ad81db001e1ccb72d6b5ad3b5a03b40038000), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 11205277) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1859183978838) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2596576167306) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1109119267
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc00fc033f00cc3003300000033000cf0033300
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d000c403f103fc433cccff00300c0f0303fcc
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2330c8c33233cc803fd330f4c33d33cf4c032
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc30f30f3cccfce30338ccce30f3800f3
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1112319267
noncomputable def c608tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0330c0cf3033300000033000cf0033f00
noncomputable def c608tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc33330c0fc333c0c0c033300c0f030330c
noncomputable def c608tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c608tlll c608tllr
noncomputable def c608tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c400310c0c43fcccf33033ccccf333fcc
noncomputable def c608tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f73f3103fc73331cf0c403310ccc43f31
noncomputable def c608tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c608tlrl c608tlrr
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c608tll c608tlr
noncomputable def c608trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8cffd300c8c3fd30cf4cf3d00ff40ffd
noncomputable def c608trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc8c3f203fc80cf233cc800f2303c8ccf2
noncomputable def c608trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c608trll c608trlr
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcc0ff30ffcc3cf30c3cf30f3cf3ccc3ce03338ccce00338cc0e30c38cf0e30338cfce
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c608t⟩
theorem c608tlll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlll.values = true := by
  decide +kernel
theorem c608tllr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tllr.values = true := by
  decide +kernel
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c608tlll c608tllr (by decide +kernel) c608tlll_closed c608tllr_closed
theorem c608tlrl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlrl.values = true := by
  decide +kernel
theorem c608tlrr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlrr.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c608tlrl c608tlrr (by decide +kernel) c608tlrl_closed c608tlrr_closed
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trll.values = true := by
  decide +kernel
theorem c608trlr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trlr.values = true := by
  decide +kernel
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c608trll c608trlr (by decide +kernel) c608trll_closed c608trlr_closed
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1118719267
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd300c80ff1300f40cfd0cf303fcc0000330000c0300031
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f330c3cc03f330f38cfce03fc8c0ce333383333
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1125119267
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd03fc73fcc000c4c03dccf3330cc0cf30300c000033000cc0303fcc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf30f333ff830f303fccc03e303f800f233ff4c03203fc8c3fe
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
