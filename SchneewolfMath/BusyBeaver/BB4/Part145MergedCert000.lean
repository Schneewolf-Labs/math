import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c0M : Machine 4 := unpackMachine4 1037148477
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00800ec0380cdcfc4ff1ffc70cd
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 541148477
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30030038003c00b0cd0008c02c3c703103c4c0c00c0c3000c40cd
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1181148477
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc03403100c0c3030300f1
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cf0c2000b0020308cc2
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 573148477
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c300f80c3cc0b0020c08f0203340f1c3c4c0c00c0c3000c70cd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1213148477
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300f80f3cf0b0020f08fc203340f1c3c4c0c00c0c3000c70cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 12032356477
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf000f003c00b0cd0008c02c3c703103c4c0c00c0c3000c40cd
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 12672356477
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1003403100c0c3030300f1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c2c3370020308cc2
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 20483556477
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337002c03bff10fc73f13fc40cd
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 20486756477
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337002c03bff10fc73f13fc40cd
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 20489956477
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f000b002c0380cdcfc4ff1ffc70cd
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 20499556477
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b2e70005402cb9c00000bb2e700a83000b9c0000b6b59a80057dad66a0000165ae700002aed66a0000a0b59a8005782d66a02a2a0059a800000000180418a0000600002800040c000b65d9a80057aed66a0
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5acd8152a0c000e0540002ecd8150000b5cca04a8300002810000000ca040005973281000b6b2d130002aecb44c015ebb2d13000282cb44c2a2a002d130002d96b44c015e0b2d130057dacb44c
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766294464) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaf402d6b2e2bd165dacb805402d6b2e2bd0005acb80545acbb2e0150005acb80545976b2e01500b2ecb8054000030245500002cb8002dacd83d015005cea64002d9737a101500b361540542ecbb2e
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x85acb5cf00200b2d73c0082ecb5cf00216b596dc0082ed65b70160bb596dc0585ad65b700200b596dca8800165b7002165d96dcaf45ad6b2e2bd0bb5acb80545ad6b2e41a0000163c05802d65b7
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22597692206) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93796373) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16b5976b02d6b2ec005ad65aecb059765ac0058000), (unpackWindows 6 3 5 0xa8a80af015054180028000), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766294464) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22597692206) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93796373) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 20502756477
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f31ff300313333ccc3f30c31
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdffc40cd0fc73f13fc70cd
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf3803fc00b00ec33b03f
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 20505956477
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7ccc00c7031c3c0c0c00c0c3003c0ccc
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc02f00b00e03370cdcfc4ff1ffc7002
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 20515556477
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337002c0fbff10fc73f13fc40cd
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 20521956477
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc00c7031c3c0c0c00c0c3003c0ccc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002300b03effc40cd0fc73f13fc70cd
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 20531556477
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fcc3030cccf333fcc
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cdcfc4ff1ffc70cd
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03fc0fb0fecff80ff
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 20534756477
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4cccf330031c3c0c0c00c0c3003c3c0c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0cdc00b03e3fc7ff1f3c43f1cfc40cd
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 23616356477
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc03403100c0c3030300f1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00cc0300fccc2c0080c2c308003
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 24256356477
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300203083cd03370cdcf340f1c3c4c0c00c0c3000c400d
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc03fcfccff303fc0f3c3ccfc20f0b3c200cc3f3
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 24704356477
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c30cc3c3300c0300330000c300300c0c30330
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c700f1303c70031ccc30f30cfcc3000f1
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0034fcf1ff3c43cf1c33c4ccf1f33c73cf1
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c3c030fc0c2c0334c002303080003
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 24832356477
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0b0020c08f0203340f1c3c4c0c00c0c3000c70cd
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 25472356477
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cf0f3cf0b0020f08fc203340f1c3c4c0c00c0c3000c70cd
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 372477
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0cc0c330f0cc03030000c0c030f00c00330
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4f30cfc030330cccc33f30c
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1333c7ccf10f3c40cf1cc3c4f0f1fc3c70cf1
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030bc0023030b00cdff3c7000d00334c002
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 388477
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c3370020c080f1c3c4c0c00c0c3000c40cd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 67596477
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c3370023fc7ff1033700e
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 70796477
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c3370023fc7ff1033700e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 73996477
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f00e0c0f303c3340023fc7ff10337002
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 77196477
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c0030c0f303c3370023fc7ff1033700e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 89996477
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f100c703103c4c0c33300f000c0c30c3c3ccc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03c038303cc0f00230080cd3fc7ff1c337c02
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 93196477
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c7ccc00c70f1f0330f03030c3000c303003c0ccc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0f0cdc00bff1cfc4ff1033700e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 99596477
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c3370023fc7ff1033703e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 105996477
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f100c703103c4c0c33300f000c0c30c3c3ccc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f03e0c0f303c3370023fc7ff10334c02
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 109196477
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c40313333ccc03c70f03030c3000c303003c3c0c
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303c0f8c03cc0c0cdc334ff10fc73f1ffc7002
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 118796477
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1f33003103c4c0cf0300f000c0c30c3c0ccc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03c0f8303cc0c0cdc334ff10fc73f1ffc7002
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 121996477
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf103c7ccc00c70f1f0330f03030c3000c303003c0ccc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f00f03e300c303330b0cdc00b00d3fc7ff10337cc2
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 125196477
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f1f330031c3c700c30300f000c0c30c3c0ccc
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3cc0cf03fc0f002c0fb0cdffc40cd0008303
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 128396477
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c3370020c0c0f1c3c4c0c00c0c3000c40cd
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 192396477
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003c0080c2c30b003
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1536396477
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0f0020c0cf0303340f1c3c4c0c00c0c3000c70cd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2816396477
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0f0020c0cf0303340f1c3c4c0c00c0c3000c70cd
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 4096396477
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30f303c0083033c0f0cdc3c40cd00c403030c0c0c03c4002
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 7936396477
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c0031
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303c3370020c0cf03
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 10496396477
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30f303c0083033c0f0cdc3c40cd00c403030c0c0c03c4002
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 14336396477
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0f0020c0cf0303340f1c3c4c0c00c0c3000c70cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15616396477
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c0c00c7c3000c0c303030c31
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c303f337002cc0c0c3
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 16896396477
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c303033031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c008c020c0cf03
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 22016396477
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0f0020c0cf0303340f1c3c4c0c00c0c3000c70cd
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 23296396477
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00800d03370cd00c40f100c0c3030330f1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c0c3c30c303c308003c00f303
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 384396477
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55223749aa0002b5c850c000a3749aa0002800050c0000000060146280001800000d720601548800050c
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a8c000dc5400000032810000e40ca04aa300002815522d749aa15488dd25345522d7494d22a30000281
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727525032) c48tll c48tlr
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa45526ba54e915006e91b015526ba54c00049ae403a45401ba92a91549aea4a015401ba46e91500003028aa8e935d1405500003028aa8e9362e40003a4d7158aa8000e2e4aaa3a4d8b92aa8e935d1405549aea22
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380217202453) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6ba4374a4d7006e749ad7200018000), (unpackWindows 9 3 5 0x45542aa8aa4691500aa8a8c55180028000), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727525032) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380217202453) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 3008396477
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2109806e4642a0c0000a06136806ecd884260029190109806e464000a0001032136800acd8000000006010628000180450a0000600056806ecd8
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4260565cd40028dd66a104263759a861098dd66a19a28000dc5410981566a10000000ca0668a000050d2a0c000dc5610981566a1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648384209537) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x84d000028a81080dd99b9842037666e40540000302042005666e610801599b9000a3765cd41098dd973584263765cd40080dd99b9
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x84d001bad4c1083b2e84f8420ecba13e134000ab530420acba13e1082b2e84f0000ecba05c054006eb1b0020acba13c0083b2e84f
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281701390906) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270294284085) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6ec815900dc00280018000), (unpackWindows 11 3 5 0x134521098213842008400084268015054180028000), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648384209537) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281701390906) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270294284085) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 4288396477
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x198660540028e167a900019820a04aa300002810000000ca04aa3000381500379833360002c330ca000363833360002800050c000000006014628000180000accc32800578070cd8
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x243832d4c009660cb5300010cc245c000333040300010cc100c0550070b1b00243866908000419986d01540000c0812a33306650001065b72412a007066504a90cc19940096619a42
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685873213) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x330c8e1983330cc19980070cc1838300018000), (unpackWindows 5 3 5 0x12015455180028000), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685873213) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 8128396477
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3936806ede0472600291b3936800ade02b5bb741171ad6edd045c015a01bb780002800040c000bb74103114280001800000000060106280001800001b740600056edd045c
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56ba176a12b5ae85da8668a00037159a280001434a830003715000ae85da8668a00002810000000ca05ad46dd0bf00151b742fc0ad46dd0bf02a0c0000a040003a03281
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222321300588) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39340000a2ae4d0000e8e9a8e0ddb9b96a38056e6e4a8e0ddb9b901500000c080028ddb7354726376dcd51c98dd86a147260561a840028dd86a14726056dcd4a8e015b9b9
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3934000ac53e4d001bb14ca8e3b6e84f2a38adba13da8e2b6e84f6a38edba13dad43b6ee420000edba05c0543b6ee422b50adbb909ad42b6ee422b50edbb908054006ec1b
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22594121282) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844346713761) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xddb02b7b741db72b6e00dc00280018000), (unpackWindows 14 3 5 0x1a8e151c9a288e4dad695ad015bc9a1ad415a8015054180028000), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222321300588) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22594121282) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844346713761) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 10688396477
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5dc828100013750a04aa30000281015a01baf40002de6ebd00000000ca0406c8dd79b801b3375e6e0002800050c000000006014628000180000aebbae8006cddd79b8
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15401ba86c0005e6ea1b00017740c080003aee4030000ebba05c0033aeecc1000cebcdd940028dd46a90001375dc540005dd7715000a375dcd40550000302
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949760789) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5dd79bae375dd79baeebcdc01b80018000), (unpackWindows 5 3 5 0xaa2a8c00180028000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949760789) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 15808396477
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2319806e4642a0c0000a06336806ecd88c660029190119806e464000a0001032336800acd8000000006010628000180450a0000600056806ecd8
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4660565cd40028dd66a104663759a863198dd66a19a28000dc5411981566a10000000ca0668a000050d2a0c000dc5631981566a1
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648384209537) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8cd000028a81188dd99b98c6237666e40540000302046205666e631881599b9000a3765cd41198dd97358c663765cd40088dd99b9
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8cd001bad4c118bb2e8cf8c62ecba33e334000ab530462acba33e318ab2e8cf0000ecba25c054006eb1b0022acba33c008bb2e8cf
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2419140344378) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412028204853) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6ec815900dc00280018000), (unpackWindows 11 3 5 0x1345231982338c6208c4008c668015054180028000), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648384209537) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2419140344378) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412028204853) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 17088396477
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28e167a9000198660540005b5981500016d20a04000000328100019820a04aa30003815015e01c3360002eb30ca0000acb6b280002800050c000000006014628000180000b0cc3280aa30000281
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x263832d4c009e60cb5300010cc265c0006b304030000cb6900c0550070b1b0027986690805500003020026386690813a43306650001065b53413a007066504e9acc19940004330403
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685873213) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x65b56d6730c8e19832dacc21980070cc1838300018000), (unpackWindows 5 3 5 0x13015455180028000), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685873213) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 22208396477
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xae55dcd40028dd46a1000aa55dcd40005dd12812a0c0000a0400000032812a0c000dc540568dcabd0015aa52af40056b94abd0000aabbb1100000000180418a0000600002800040c000aebbb110056806ebd0
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x170372a92c05c294aa4b0170e52a92c0003aee8970170375e4e80002aee897015001ba86c05c295793a000ae551b8405400003022e2401b9574b89294a55d2e24e529574b890dca55d000aa551b8405c395793a
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685602613) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x375dcaba95775dcabb80370dca7294a5280018000), (unpackWindows 5 3 5 0xb8015054180028000), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685602613) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 23488396477
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeb48a04aa300037152a8c0000a04000000328100015720a04002daaeaa0015a01bab20002800050c000000006014628000180000aeabaa80002d5d6ac8
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15401ba46c00055d691b0000eab900c0005aae4030000eaba25c0035aaeb4501540000c080028dd57350000eb55c540028dd26a9000ceabad1400055d1302
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90003221) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55d675ab57546eadaae755c01b80018000), (unpackWindows 4 3 5 0x15455180028000), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90003221) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 515596477
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c0330c0c3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430dc3c43f1cfc4331ccc40310f30fccc0c40f1
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2cc080c2c30b002300b3cdc3343cd0008302
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03000f0030c0f0ce0f3b30ec03830e033b3ce
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 518796477
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0fc400d0c340f1c0c4331ccc70f1
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xecc0b0c2cf0b0020f373cd0008c02
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003cc3b0cecf3b003
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 521996477
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cd0fc400dccc40f1c3c430d
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0383c2cf0800ecc080c2c008c020c0b0c2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0030c0f3030f3b3cecc380cec338003
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 525196477
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c43ff0cffc0300ccc3c033f0000c030300c3c333f0
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd003c700f1003370f31c0cc4c33103cc4cf31
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc02300080c02c300b0fcdc0f34c3cd03f34cfcd
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0303c0f0f0333c0f03030303b0c0e00c0cc303
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 531596477
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x452e01c62c0aab80038b02aae01c62c0002800040c0000000060106280001800000c938600002b24e40c
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401b2f2400049c32812a0c000d854a830000281452e38c62c0aabc6318b0452f18c62c00000003281
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733246331056) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2918c5974a8a0e3165d015518c5974055007165d2a2838b2f24055462cbc92a2918b2f240550e3165d
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15118b254c0028e2c92b000b18b24ac0544592a3a00011649c580028d92522000b1649488054006c91b
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579074) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22831877065) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22c946311c6201c5927462c1c5801b00018000), (unpackWindows 6 3 5 0xa8a00aa015054180028000), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733246331056) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579074) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22831877065) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 534796477
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6cd2f39b801b239ce6e006cce739b801b379ce6e0acc80039b8000000006014628000180000a000143006c80739b8
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15801bb3440003a97715000d4bbb2840003a90281000b3752f00aa300002810000000ca04aa30003715
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29186685368) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000c080035e73765000d4bcdd940030e73765000d39bb3440035e6ecd1015801cdd940034e73765
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa39ba8cc0004e6ea1b000179ba86c00052ee40300013750c080004dd4816000a37518a8055006ea1b
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98337538) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820440273) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d4bcdd4a5e779ce7398e7300e74bbaf374e6e1cdc01b80018000), (unpackWindows 6 3 5 0x5600aa2a8c00180028000), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29186685368) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98337538) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820440273) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 537996477
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc400d0c370f10cc733103c43f1
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2cc08f02c30b0020f373cd0008c02
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0f3cec03b30ec338003
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 541196477
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0fc400d0c340f1c0c4331ccc70f1
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xecc0b0c2cf0b0020f373cd0008c02
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003cc3b0cecf3b003
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 547596477
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0fc400d0c340f1c0c4331ccc70f1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecc0b0c2cf0b0020f373cd0008c02
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003ccfb0fecffb003
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 553996477
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c4fcc00c43313c30ff03030f3000c0c3033c0ccc
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0200083cdcf37002033430dcc3400d0fc73f1c0370cd
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8f3e30f803ec0fbc3e3f0bcc2cf0b0c23c0bf02330bfc2
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f303000cffefffbcfec3f8cfecffb003
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 557196477
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c43ff0cffc0300ccc3c033f0000c030300c3c333f0
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd003c700f1003370f31c0cc4c33103cc4cf31
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0080c02c3008cc02c3f34cfcdc0f34c3cd03f34c002
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0303c0f0f0333c0cc303c30f80303c0c0c3303
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 563596477
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6d8075ac0000b0b65aa0aed8003ac001b76cb6b00002800050c00000000601462800018000010b4c600002c2d350c
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x365b0da10001698ca04aa3000381500016cb6054aa3000028101b63ad6b0006db6b5ac001b75ad6b000000003281
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29500332736) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000302000c3ad61b400336b586d000d5ad61b4057007586d000c3ac376400336b0dd9000d5ac376400365b586d
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28eb0b3b015401c2c6c00036b0b1b00015ac2c6c0555616cce00015858c080005616996000a3859ca800065b0403
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56656642) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23354346969) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x85b3585ab5ab6b51d6b96d403ac2d3ad60dac075865b000e16cb40018000), (unpackWindows 6 3 5 0x5700aa2a8c00180028000), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29500332736) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56656642) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23354346969) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 566796477
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x81735541869d05206000005016a05c00032150d39f4184d5400001554186931a8174184c85434e7c0003550205cd00001a2c14e7c00035501a185000003000000000000c008185000003000001400002030539f4184d540
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xd6a04184d05d0053800d07d84d6a06135574135a8000d55d0456a06135574115a8106134175a8170002cd216a05d061d348452060000d015000000003140400004184c50135a180003405456a000355741
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235871013963009) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8172154187538015a0d542062000143418388a05c800000b0e0000154184c59a817550613360052000001808014e6135507d5cd3984d541f4014e0035507d0053984d07d85734e61341f615cd3800d541f5735a00000602
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15a613418835cd6984d0620c00054d54183b00014355060ee05cd0d54183b81735355060ee05cd4d060e6a0052000d0606e05cd0d060e6a0056935508189735a4d54206200015341839a9735a0034181b
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408305584578658) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408253824769889) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x5506184d50035506134d54035506134000d00000c0000), (unpackWindows 13 3 6 0xd6a015a81735a00569a8175cd38014e81734014835a185206000140000), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235871013963009) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408305584578658) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408253824769889) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 569996477
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33430dcc340cd0fc400dccc40f1c3c700d
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0c2330b3c2300b302cf34002c0080c2
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cff8003c0fb33ec3fb003
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c71M : Machine 4 := unpackMachine4 573196477
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3430d03370cd0fc73f1ccc40f1c3c400d
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3c200fb03ecc08f02c008c020c0b0c2
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3c30ccc30c0f303cff8003c00cf03
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1856396477
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8300036158a0c000d856283000028145b23649150a8300002810000000ca040070d92aa8459c364aaa0002800040c00000000601062800018045a2000103000c8d92454
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45a2364948f28b324a747015001b246ed14006c91b000a364948c194006cb4ab65001b2d2805400003020000c9572e728b3255cb9b4500000c08000324a717
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3473286379697) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b2401b00018000), (unpackWindows 12 3 5 0x45b2006728b22d1b6500ca2d1400a88a0c54180028000), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3473286379697) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 3136396477
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80dd575d0000000ca04aa300037150020374aec410b806eac8000000006014628000180000a0001430aa30000281
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeabb10c055006e91b000a37498ac00055d84030000842100c00061084030000ec2100c0003a4c817
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aec0dd51ba4eab80373b08c21084200018000), (unpackWindows 5 3 5 0x10015455180028000), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 4416396477
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x43139baf4410c007375d043001baf4400000032812a8c000dc5410c0e6ebd1862f39ce6e218b80739b8862e39ce6e0002800050c000000006014628000180862e000e6e0aa30000281
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2039ba98c0084e6ea63000a37518ac0003a8c817015401ba86c0004dd4d4300014d2100c00021084030001a42100c0080dd4c32043139cdd740550000302002137530c80003a9a403
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71955855197) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d4d4dd41ba939cc73980739cdc39b80375348d21084200018000), (unpackWindows 6 3 5 0x10c0010015455180028000), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71955855197) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 8256396477
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29c32812a0c000d85516ab26c9c02a0c0000a040000003281000a0001030002c14e40c0000000060106280001800001053860116a806c9c0
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150c9b216c054006c81b000a364148c002cd9052301500000c08054320ab3a2a2d3642aa4a8b0d936552a2d364d954000320a717
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724521519785) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26c98d939b2036420a7326c00d8c8280018000), (unpackWindows 5 3 5 0x1516015054180028000), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724521519785) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 10816396477
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce955d7400000032812a8c000dc540033a4cbc101ae374aac006bd5d2ab0000000006014628000180000a0001430aa30000281
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd262b0000e93205c055006e91b00012aba46c0003a4840300012640c0800021084030001242100c00055d2403
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xe956ae90dd2955c01b9d263a48921084200018000), (unpackWindows 5 3 5 0xaa2a8c00180028000), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 15936396477
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca0668a000050d2a0c0000a041d9806e464ef6601b919268a0000281ec7601bb363b1d800acd8047601bb3611428000180000000006010628000180000a0001033bd9800a464
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d8815976def620565db41de8dd99b9ef7a05666e400e8dd99b9ef7a37666e41d88dd6db1ef62375b6c7bd88156db19a28000dc541d88156db10022375b6c41de81599b9
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722359826197) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bd98dd6623003aacbbb1c0028dd66230766055988fbd981566230766375988fb340003a3a0000eb3225c054000030207623765db7bd88dd976decd000028a8054006eb1b
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b34000ab53ecd001bad4c1debacc8cfef7aab3233c00ebacc8cfef7aeb3233fbdebb2eec7003aab3233c00ebb2eec7ef7aacbbb1c0003b2eec7077aecbbb1c1deaacc8cf
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128491646663) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296223597) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bb205646eb015600dc00280018000), (unpackWindows 14 3 5 0x3bde83bd003b3453bd983b3ef620ec4008f668015054180028000), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722359826197) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128491646663) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296223597) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 22336396477
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8300036152e2c01b2b240000003281000ac92b0f0a8300002810001253ca0716a80718b0c5aa38c62c0002800040c000000006010628000180c5aa000e2c316ac6318b0
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c462c95b000b164958c0028d925230000c929e5c054006c91b017038b256c05400003020170364aca8b8b0e316552e2d18b2b24b8b00716552e2d18c595405c4592b2a
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 793241635529) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x116486c946311c6201c63160e2c00d8c9280018000), (unpackWindows 6 3 5 0x5c1716015054180028000), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 793241635529) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 23616396477
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000c08aa30003715000ce932914aa30000281000000006014628000180000a00014300000003281
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa37498ac055006e91b0001265246c00032924030000842100c00049084030001492100c0003a4c897
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77140738) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ca32921ba401b9d265248921084200018000), (unpackWindows 4 3 5 0x15455180028000), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77140738) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 4544396477
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3370f100c40f10034ff0ffc0cf000c0c30f3c0c0c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f0ccf3333ccc3c200cf002cf34fcd030b033
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 10944396477
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc03c400cdc03370f310c033003103cc400f1
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc02300080c02c3008cfcd30f340fcdc3f343fcd
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3c3f3303c3f0f33c0cccc33303ccccf33
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 17344396477
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d03340f13030031c3c7cf03fc3c3000c0c3033c3ff0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff33330cc3333ccf002330b3cd33343cd3f34fc2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 22464396477
noncomputable def c83tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c033f0cf3c3f0f00f3c0fcf0cc3c33f300c3c33030000c03030cccc0f0f0
noncomputable def c83tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc30ff0cfcc33330c3cc303f0c0c030fff0fffc03ff03cfc3f3f0cffc0330c
noncomputable def c83tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c83tlll c83tllr
noncomputable def c83tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c370f0dff3c73cf13f3c7000df33c70cf1333c700f1c00c400f1033c43cf1
noncomputable def c83tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cdc0f34fccd0f3373ccdff3370ccd33337c0cdc0334c0cd03337cccd
noncomputable def c83tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c83tlrl c83tlrr
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c83tll c83tlr
noncomputable def c83trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff34c002cff37cfcd0ff34ffcdc3f37f3cd03f3733cdf0f3433cd3cf34cfcd
noncomputable def c83trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cccc333f30cfc033330cc0333f3f0bc3c233f0bccc2f0308ccc230f08c033
noncomputable def c83trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c83trll c83trlr
noncomputable def c83trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033f3fccc3f33cfccfff3333ccc0f33c3cccf3330cccf3333fcccfcf33
noncomputable def c83trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc3f3f33cffcf3fcfcfff33f03cff333ff0cfc333f3ccff0f3f
noncomputable def c83trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49983) c83trrl c83trrr
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c83t⟩
theorem c83tlll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlll.values = true := by
  decide +kernel
theorem c83tllr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tllr.values = true := by
  decide +kernel
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c83tlll c83tllr (by decide +kernel) c83tlll_closed c83tllr_closed
theorem c83tlrl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlrl.values = true := by
  decide +kernel
theorem c83tlrr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlrr.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c83tlrl c83tlrr (by decide +kernel) c83tlrl_closed c83tlrr_closed
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trll.values = true := by
  decide +kernel
theorem c83trlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trlr.values = true := by
  decide +kernel
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c83trll c83trlr (by decide +kernel) c83trll_closed c83trlr_closed
theorem c83trrl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trrl.values = true := by
  decide +kernel
theorem c83trrr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trrr.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49983) c83trrl c83trrr (by decide +kernel) c83trrl_closed c83trrr_closed
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 23744396477
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f03cfc0fcf00f3c33cf00cfc030f0cc3c03f30000c03030cfcc0f0f0
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33370ccdc3c3400cdc033400f1c03c4300ccffc0fff0c00c40f0d
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3308ccc20ff34c002033080fcdc3f34c3cd00f3703cd0cf34cfcd
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff0f3fc3ccccf330fcccc3330cccc0333c30cccc33c0ccc0f33
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 25024396477
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135aebd313ecd6b5ab02ab2000eb013ec8075ab0000000006014628000180000a00014313ec8eb5ab0
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135ad74f4aa30003815000a3ad74f4aa30000281025e3ad6ba0097d6b5ae800135aebdd00000003281
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488584424) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27d5ad6da80550000302027c3ad6da809f0eb5d654fac3ad59553eb56b5655015401d759409f56b5d65
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135ae9fec09f0eaccdb027d5ab336c00056baea700015d7520c00056ba997015401c326c0028eba7ab
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91567235) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1368752870997) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b5d56b51d6a01d40018000), (unpackWindows 6 3 5 0x9f00aa001255180028000), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488584424) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91567235) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1368752870997) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 768396477
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf00203370cd0ccccf103c70f1f03003030c0c0c00c7cf1
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 832396477
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cd00c703100c0c3030300f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33f008cc2f30bc33
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 2176396477
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c0031
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333c3370020cccf33
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 3456396477
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c303033031
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c008333cccff33
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 4736396477
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cd00c403030c0c0c03c7002
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 8576396477
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c7c0c00c0c303030031
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c008333cccff33
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 16256396477
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c0c00c7c3000c0c303033c31
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc333f337002cccccf3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 17536396477
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c303033031
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33f008333cccff33
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 22656396477
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7f30cc00c400f10cc33330c000c030300c030f30c
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0337fcf1c003400cd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf30333c0cff033f0308c033cc334c0023030bc033
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f00cff033f30cff30f330ccfc3330c3ccf03f
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1027596477
noncomputable def c95tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x29f29f00031d291147ca7c000c74a4451f29f00359d44a0014a7c00d67512829f29f00359d44a0a7ca880000019300000007515935050000014000000a0c0000057515892831f286140000003000000000000000c005286140000003000000007515890c0000001400d675128
noncomputable def c95tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x5147c359d44a6429451f0d6751299052947c359d44a6400529f0d6751299000147c359d44a647ca51f0d67512990a51488359d459585145220d67516561f29488359d459580005220d67516560529488359d459580145220d67516560a7ca7c000000a64
noncomputable def c95tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5814781635483992) c95tlll c95tllr
noncomputable def c95tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x51475159351f0529451d4564d47c29f29475159351f0000051d4564d47c00529475159351f147ca51d4564d47c2947ca75159351f1f29f29d4564d47c0147ca75159351f0000529d4564d47c29f28e0000d681d147ca3800035a07414a7ca75159351f1451f29d4564d47c
noncomputable def c95tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xa7ca1800000d6150000000d67515854a3a068000000c0d000000000003140400000115890c501005286000003585547ca38000c751800052860000001405451451d4564d47c01451475159351f0a51451d4564d47c29f28e00031d4600a7ca18000000501
noncomputable def c95tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2245401881241506940) c95tlrl c95tlrr
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1464030258223401572) c95tll c95tlr
noncomputable def c95trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x14a59d4597e24000051675165f8914a7ca0000197e24a51f28359d4567d5147ca0d675159f5f29f28000065f897ca7ca0d675159f4000528359d4567d14a7ca0d675159f4a51f28031d45f397ca7ca00c7517ce4051f28031d45f395147ca00c7517ce4051f28359d4567d
noncomputable def c95trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x529f2800d674e460147ca00359d3919f29f2800000060251451459d4597e2400052800000060200014a59d4568899f29451675165f8901451459d4597e24001451675165f8929f29459d4597e2547ca51675165f8914a51459d4597e24a51451675165f89
noncomputable def c95trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5811015406477193) c95trll c95trlr
noncomputable def c95trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x7ca7ca00000c89d800000167515890351451459d456893805145167515a24e29451459d4568939f28e8000000da5a14a51459d456893947ca5167515a24e00051459d4568938014a5167515a24e5147ca00359d391800005167515a24e29f29459d4568939f2945167515a24e
noncomputable def c95trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x145147d67515932b7ca3a000000c75ac05147d67515932b14a51f59d4564cadf2947d67515932b29451f59d4564caca7ca7d67515932b51f29f59d4564cac00001567515932b14a7ca0000d6746df29f28000359d1b00529f59d4564cac00147d67515932b
noncomputable def c95trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90709712805147) c95trrl c95trrr
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 743642045287452230) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372095076640513849) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x359d00031d59d4560000d60d675100000c751589000003000000), (unpackWindows 32 4 6 0x7ca3a051451f29451f01451f7ca51f14a51f00051f51f29f29f29f00529f5145142945140145147ca51414a51400051451f29429f29400529400001451f28e29f28e5147ca2947ca0147ca7ca7ca14a7ca00014a29f286005286000005000000), c95t⟩
theorem c95tlll_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlll.values = true := by
  decide +kernel
theorem c95tllr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tllr.values = true := by
  decide +kernel
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5814781635483992) c95tlll c95tllr (by decide +kernel) c95tlll_closed c95tllr_closed
theorem c95tlrl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlrl.values = true := by
  decide +kernel
theorem c95tlrr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlrr.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2245401881241506940) c95tlrl c95tlrr (by decide +kernel) c95tlrl_closed c95tlrr_closed
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1464030258223401572) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trll_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trll.values = true := by
  decide +kernel
theorem c95trlr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trlr.values = true := by
  decide +kernel
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5811015406477193) c95trll c95trlr (by decide +kernel) c95trll_closed c95trlr_closed
theorem c95trrl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trrl.values = true := by
  decide +kernel
theorem c95trrr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trrr.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90709712805147) c95trrl c95trrr (by decide +kernel) c95trrl_closed c95trrr_closed
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 743642045287452230) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 3) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372095076640513849) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1030796477
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1568b5d56a855a2374d4d00028dd36a855a2374daa0002b5d56a8000a0001431568800050c0000000060146280001800000d724600002b5c950c
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aace9b62e40003a6d7150000eab5c562ab00038b90000e48ca04aa300037152a8c0000a062a300002810000000ca062a30003715
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471216964916) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15556bac980550000302b4540000c080554daeb268aace9b5d14aab3aad7452aaceab62e62ab3aad8b92aace9b5d162ab3aad745
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb45556bab6c0554daeadbb45536bab6c05555aeadb000156b920c055006e99bb45536bad5ad1555aeb56000136b920ed15006e99b
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098014051150) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382425938105) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1aea8dd3ab5d36b80373aad74dad7240018000), (unpackWindows 9 3 5 0x45562aacab46d1500aa8a8c55180028000), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471216964916) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098014051150) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382425938105) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c97M : Machine 4 := unpackMachine4 1033996477
noncomputable def c97tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d6a8e597a8f5aa0001430002be4950c000a3965ea00003e49180000000006014628000180f58a0000600002800050c
noncomputable def c97tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318e59956cb56206655b0058e59956c2c6396655b2318819956cf5aaf9654f0058819956c2c6206655b2b18819956c
noncomputable def c97tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4220491502908) c97tllll c97tlllr
noncomputable def c97tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318be5956cb56239655b0058be5956c2c62f9655b23188e5956cb56396655b00588e5956c2c6239655b2b188e5956c
noncomputable def c97tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5406677e2d58cb9956c015406677e2318cb9956cb562f9655b0058cb9956c2c632e655b2b18cb9956c
noncomputable def c97tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2961579545964) c97tllrl c97tllrr
noncomputable def c97tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2961620702572) c97tlll c97tllr
noncomputable def c97tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb150e59df8ac5596677e2d556599df8015439677e0b156599df8ac5406677e2d550199df8015596677e23156599df8
noncomputable def c97tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1552e677e2b153e59df8b554f9677e0b153e59df8ac5439677e2d550e59df80154f9677e23153e59df8
noncomputable def c97tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410833878520) c97tlrll c97tlrlr
noncomputable def c97tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15eb000060d57ac0000a0400000032810001248ca04aa300002818c552e677e2b154b99df8b5552e677e2aa30000281
noncomputable def c97tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac62ccee2a4b18b33b8a98c62ccee2a4002b33b8a9aa8c000e4555eb000391500012cbe454058b33b8a9
noncomputable def c97tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949761301) c97tlrrl c97tlrrr
noncomputable def c97tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761630662136) c97tlrl c97tlrr
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410820509176) c97tll c97tlr
noncomputable def c97trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f33b8a9ac632cee2a6d58cb3b8a9f5ab2cee2a4b18cb3b8a9f5aaccee2a4002cb3b8a901632cee2a6318cb3b8a9
noncomputable def c97trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15eb4b2fac957ac39658f55eb3e5963d57ac000eb26d58f33b8a92c63ccee2a6318f33b8a9ac63ccee2a7d6af33b8a9
noncomputable def c97trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23877367977) c97trlll c97trllr
noncomputable def c97trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22af0003b4a8abc0002cca2af0e59b328abcf966ccad55000030257ac01cb9955eb65f2e6501540000c0805565f2f26
noncomputable def c97trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c552cb3d9ab15000cf662c552cb3d98b15000cf662abd2cbed2a2af4b2fb4aaabd2cbed2a315000cf66
noncomputable def c97trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2933194242890) c97trlrl c97trlrr
noncomputable def c97trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1506270181717) c97trll c97trlr
noncomputable def c97trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb150e5cf668c5597cbd9ab1565f2f66b55597cbd9ad550072f662c5401cbd9a3150072f66ac5401cbd98b1565f2f66
noncomputable def c97trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401cb26e2af65f2b72000197c920eb153e5cf66ac543973d98b153e5cf668c54f973d9a2af0072b72
noncomputable def c97trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410833891174) c97trrll c97trrlr
noncomputable def c97trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaf0072cdbaabd2cb336caaf0072cdb8abc01cb36caaf4b2ccdb2abc003336e2af000ccdbaabc003336e2af4b2ccdb
noncomputable def c97trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaabcf97336caaf3e5ccdb8abcf97336e2af0e5ccdb8abd97cb36eaaf65f2cdb2abc397336eaaf0e5ccdb
noncomputable def c97trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734277872859) c97trrrl c97trrrr
noncomputable def c97trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115193937051) c97trrl c97trrr
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960653471590) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3116186712233) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xf97072e4b997cb239672cc8199cbe401ca597cb2c0018f9240018000), (unpackWindows 19 3 5 0x1557a2af155e57adeb56d58d6318c6258c4058daaaac5518a8b1500aaaa8c55180028000), c97t⟩
theorem c97tllll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tllll.values = true := by
  decide +kernel
theorem c97tlllr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlllr.values = true := by
  decide +kernel
theorem c97tlll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4220491502908) c97tllll c97tlllr (by decide +kernel) c97tllll_closed c97tlllr_closed
theorem c97tllrl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tllrl.values = true := by
  decide +kernel
theorem c97tllrr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tllrr.values = true := by
  decide +kernel
theorem c97tllr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2961579545964) c97tllrl c97tllrr (by decide +kernel) c97tllrl_closed c97tllrr_closed
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2961620702572) c97tlll c97tllr (by decide +kernel) c97tlll_closed c97tllr_closed
theorem c97tlrll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlrll.values = true := by
  decide +kernel
theorem c97tlrlr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlrlr.values = true := by
  decide +kernel
theorem c97tlrl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410833878520) c97tlrll c97tlrlr (by decide +kernel) c97tlrll_closed c97tlrlr_closed
theorem c97tlrrl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlrrl.values = true := by
  decide +kernel
theorem c97tlrrr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlrrr.values = true := by
  decide +kernel
theorem c97tlrr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949761301) c97tlrrl c97tlrrr (by decide +kernel) c97tlrrl_closed c97tlrrr_closed
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761630662136) c97tlrl c97tlrr (by decide +kernel) c97tlrl_closed c97tlrr_closed
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410820509176) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trlll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trlll.values = true := by
  decide +kernel
theorem c97trllr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trllr.values = true := by
  decide +kernel
theorem c97trll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23877367977) c97trlll c97trllr (by decide +kernel) c97trlll_closed c97trllr_closed
theorem c97trlrl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trlrl.values = true := by
  decide +kernel
theorem c97trlrr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trlrr.values = true := by
  decide +kernel
theorem c97trlr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2933194242890) c97trlrl c97trlrr (by decide +kernel) c97trlrl_closed c97trlrr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1506270181717) c97trll c97trlr (by decide +kernel) c97trll_closed c97trlr_closed
theorem c97trrll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trrll.values = true := by
  decide +kernel
theorem c97trrlr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trrlr.values = true := by
  decide +kernel
theorem c97trrl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410833891174) c97trrll c97trrlr (by decide +kernel) c97trrll_closed c97trrlr_closed
theorem c97trrrl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trrrl.values = true := by
  decide +kernel
theorem c97trrrr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trrrr.values = true := by
  decide +kernel
theorem c97trrr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734277872859) c97trrrl c97trrrr (by decide +kernel) c97trrrl_closed c97trrrr_closed
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115193937051) c97trrl c97trrr (by decide +kernel) c97trrl_closed c97trrr_closed
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960653471590) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3116186712233) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1043596477
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000a3745aa0002b5d26a82a8c0000a04002800050c0000000060146280001800000d724600002b5c950c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55006e89b015526ba49800045ae483000126b920c05500003022a8c000dc540003a2d7150000e935c5405545ae926
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59912833) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ae90dd1935d16b80373a4d745ad7240018000), (unpackWindows 4 3 5 0x15455180028000), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59912833) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1049996477
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xecddb5ac803b201d6b20aec8075ac82bb2000eb200005657814000a395daa0aeccaedac8000a395d430002800050c000ad92543000036491800000000060146280001800001595c600002d65750c
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x70eb5965015c01d65940575db59652a8c000e454000492328100012b8ca040004aed9152a8c0000a040ecd6b5ac82bb35ad6b200ecb6b5ac803b23ad6b20aec8eb5ac82bb2dad6b200000003281
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750778014408) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28e5a72a01540000c080555db2d26001d5acb3a400736b2ce9015cdacb3a405756b2ce9001c3acb3a40570072ce9015d76cb3a400756b5965001cdad659405736b5965015d5ad65940570eb2ce9
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6b2bbb000adacaeec00056b2bbb015401cae6c00856b2d5e000176c920c0028eb2bbb0020dacb5780080eb2d5e0154dacb5780550072d5e000b5969ca8000565a74201543acb57805556b2d5e
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728082218) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23369308517) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xacae395eb5ab6b51d6b76d403ad6b26d643acaed9007295dad9240018000), (unpackWindows 6 3 5 0x57000e015455180028000), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750778014408) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728082218) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23369308517) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1053196477
noncomputable def c100tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0333c330f0303c030f0033c03f30003c03c30000c030300ccc300f0
noncomputable def c100tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cc3c330c0cc0033300cc0c3303c0c0cc303ff0cf3c033f00c0303f0c
noncomputable def c100tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c100tlll c100tllr
noncomputable def c100tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c70331c00c70c31c3cc4fccc0cf303cccc3330cccccf3303fcc
noncomputable def c100tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cd033370f0dc3037030d0033733f1c3fc4c3f100fc703f10cfc7000d
noncomputable def c100tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c100tlrl c100tlrr
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c100tll c100tlr
noncomputable def c100trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c233f08c0c230c08cf023330b0fcd30008c3cd00f3703cd03f34cc02
noncomputable def c100trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ec3c38c30e00c3b030ef0c3b0c0e3303bc00ec0038c00e0303bcc0e
noncomputable def c100trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c100trll c100trlr
noncomputable def c100trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33c30cf3033300cc30333c0cccfce000cccccef3c38c0ce30f3b0033
noncomputable def c100trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf0f33ccccc0f3333ccf033330cccfc330f0cf3c3300ccc3333
noncomputable def c100trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c100trrl c100trrr
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c100t⟩
theorem c100tlll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlll.values = true := by
  decide +kernel
theorem c100tllr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tllr.values = true := by
  decide +kernel
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c100tlll c100tllr (by decide +kernel) c100tlll_closed c100tllr_closed
theorem c100tlrl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlrl.values = true := by
  decide +kernel
theorem c100tlrr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlrr.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c100tlrl c100tlrr (by decide +kernel) c100tlrl_closed c100tlrr_closed
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trll.values = true := by
  decide +kernel
theorem c100trlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trlr.values = true := by
  decide +kernel
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c100trll c100trlr (by decide +kernel) c100trll_closed c100trlr_closed
theorem c100trrl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trrl.values = true := by
  decide +kernel
theorem c100trrr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trrr.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c100trrl c100trrr (by decide +kernel) c100trrl_closed c100trrr_closed
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1059596477
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e576a8000ad925430002d70f50c00015c3e050000570f1800000000060146280001800000d924600002800050c
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x492328104375ad6b80aa300002810000000ca0410db6b5ae02ab776d6b8010dddb5ae02ab6dad6b80aadd6b5ae0
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733846887112) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555db2da601555ad71b400856b5c6d01540000c0805536b5c6d2a8c000e4540004aed915015576d71b400836b5c6d
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15ae1f0c002b6b87ab000b5ae1eac0005db24830020dae36f805556b8dbe00215ae36f80550072b9b
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22874394046) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102642305) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56b86d70395eb5ab6b5bb6b76c8039570f95dad9240018000), (unpackWindows 5 3 5 0x10015455180028000), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733846887112) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22874394046) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102642305) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1065996477
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318c5d97c742ab0f85f1d0aac5d97c74ed26385dea00555d97c745631765f1d3b49800050c000af8254300003e09180000000006014628000180000a00014300028e177a8
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15da0e1763dc768385d8f66a300038150001048ca04aa3000381500010bbe054aa300002819a8c0000a0558c4357c74c630f85f1d0aac4357c74c6310d5f1d00000003281
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480755084404) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318c42ecede563177c3b78aac42ecede2abb0bbe90b18ec2efa4256310bb3b780555df0ea6563a385e8c80550000302c7690bbe1371da0070d5da4d40000c0b18e8e17a32
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158e8e1abd3c63a386af4d58eddf0bd3563b0bb2f4f18ec2ecbd3c63b77c2f4c0550070b9ba4d401c2e6f18e8070a6a5630386bb7b18c0e1aede000177c120caaec2ecbd3
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404933828318) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3425773304257) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe1a1c2f77c003842ef85d8f8240018000), (unpackWindows 14 3 5 0x318eab1d2abb8c6158c1558c769da4e93500aa9a8c55180028000), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480755084404) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404933828318) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3425773304257) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1075596477
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000a3745aa0002b5d36a82a8c0000a04002800050c0000000060146280001800000d724600002b5c950c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55006e89b015536ba69800045ae483000136b920c05500003022a8c000dc540003a2d7150000e9b5c5405545ae9a6
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59912833) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ae98dd19b5d16b80373a6d745ad7240018000), (unpackWindows 4 3 5 0x15455180028000), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59912833) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1081996477
noncomputable def c104tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c000f0c03c03330000c030300f0c03f30
noncomputable def c104tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc33cf00cfc0ccf0cc3c00cf0c33c03cf0
noncomputable def c104tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c104tllll c104tlllr
noncomputable def c104tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc330c0cc0c33000cc0f030330c0fc3300cc
noncomputable def c104tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30fccc0cf303ccc033330ccc333333ccc
noncomputable def c104tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c104tllrl c104tllrr
noncomputable def c104tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c104tlll c104tllr
noncomputable def c104tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc70cf100fc400f1c30c70331c3cc700f1
noncomputable def c104tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034c00df0034000d0cfc733f1c3fc7000d
noncomputable def c104tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c104tlrll c104tlrlr
noncomputable def c104tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333340ccdc333700cdf3c3400cd303370f0df0c340f0dc0c34cc0df3034030d30c34cf0d
noncomputable def c104tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199693) c104tlrl c104tlrr
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c104tll c104tlr
noncomputable def c104trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c08c0023300b0fcdc0f34c3cd03f34cfcd
noncomputable def c104trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3308f0c20330830c20030b00c23030b30c2
noncomputable def c104trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c104trlll c104trllr
noncomputable def c104trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330f80c3ec30f8c03e000fb003ef00f83fc2ccf08cfc230f083cc2cf308fcc20cf0b3fc2
noncomputable def c104trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c104trll c104trlr
noncomputable def c104trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cfb0f3e33cfbc33e00cfb033e30cf80f3e
noncomputable def c104trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ccc0330c0cc0033333f8c3fe33ffb0033
noncomputable def c104trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c104trrll c104trrlr
noncomputable def c104trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfccccf330fccc0f330cccf3333c3ccf03333f0cc03330f0cc0c33c30cccc33cf0ccc333
noncomputable def c104trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c104trrl c104trrr
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c104t⟩
theorem c104tllll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllll.values = true := by
  decide +kernel
theorem c104tlllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlllr.values = true := by
  decide +kernel
theorem c104tlll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c104tllll c104tlllr (by decide +kernel) c104tllll_closed c104tlllr_closed
theorem c104tllrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllrl.values = true := by
  decide +kernel
theorem c104tllrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllrr.values = true := by
  decide +kernel
theorem c104tllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c104tllrl c104tllrr (by decide +kernel) c104tllrl_closed c104tllrr_closed
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c104tlll c104tllr (by decide +kernel) c104tlll_closed c104tllr_closed
theorem c104tlrll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrll.values = true := by
  decide +kernel
theorem c104tlrlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrlr.values = true := by
  decide +kernel
theorem c104tlrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c104tlrll c104tlrlr (by decide +kernel) c104tlrll_closed c104tlrlr_closed
theorem c104tlrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrr.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199693) c104tlrl c104tlrr (by decide +kernel) c104tlrl_closed c104tlrr_closed
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trlll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlll.values = true := by
  decide +kernel
theorem c104trllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trllr.values = true := by
  decide +kernel
theorem c104trll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c104trlll c104trllr (by decide +kernel) c104trlll_closed c104trllr_closed
theorem c104trlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlr.values = true := by
  decide +kernel
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c104trll c104trlr (by decide +kernel) c104trll_closed c104trlr_closed
theorem c104trrll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrll.values = true := by
  decide +kernel
theorem c104trrlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrlr.values = true := by
  decide +kernel
theorem c104trrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c104trrll c104trrlr (by decide +kernel) c104trrll_closed c104trrlr_closed
theorem c104trrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrr.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c104trrl c104trrr (by decide +kernel) c104trrl_closed c104trrr_closed
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1085196477
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc30ff00cfc303f030fc333f0cf3c0ccf00f3c00cf0000c03030c33c003f0
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3303cccf330cccc0f330fccc0333330cc3c330300c0ffc33ff00c3330ccc
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c105tlll c105tllr
noncomputable def c105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1003c4ffccc00c700f10ff330fcc33f30f3cc0cf3333cc03f333fcc
noncomputable def c105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd03f3403cd0033700cdc0f34cff10ffc40ff10cfc733f1c3fc73ff1
noncomputable def c105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c105tlrl c105tlrr
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c105tll c105tlr
noncomputable def c105trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fb00fe33cf80f3ec3cfbcf3e30cf8033ec0cf8c03e33f34c002f00fbc33e
noncomputable def c105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffef3ff80ffe30ffbc3fec3ffbccfe00ffb0cfef03f80cfe333fb03fe
noncomputable def c105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c105trll c105trlr
noncomputable def c105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cc3cf3033cf30f33c3cf0cf3cfccccf330fccc0f33c0cccc333c3ccc30f3
noncomputable def c105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcccff303fcf0ff30ffcc33f3ccfcf03f33f3cc03f330fccf3f3
noncomputable def c105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c105trrl c105trrr
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrl.values = true := by
  decide +kernel
theorem c105tlrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrr.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c105tlrl c105tlrr (by decide +kernel) c105tlrl_closed c105tlrr_closed
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trll.values = true := by
  decide +kernel
theorem c105trlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trlr.values = true := by
  decide +kernel
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c105trll c105trlr (by decide +kernel) c105trll_closed c105trlr_closed
theorem c105trrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrl.values = true := by
  decide +kernel
theorem c105trrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrr.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c105trrl c105trrr (by decide +kernel) c105trrl_closed c105trrr_closed
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1088396477
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c0cc33330c3cc30f00c000c030300c033f00c
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c7f0f1033c730f1003c700f10c3c4f0f1
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc002c003400cdc0334fcf1f33c43cf1cf3c7fcf1
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ccf033330ccfc0333030bc0c2300cc0333
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1155596477
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c0330c0c3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dcfc400dc0340f1c3c40310f30fcc0cc43f1
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c20038cc2030b0c20f0b0020c0b3cdc3343cd000b302
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33c0ccc330ccc3cecf380ce0c3b30ec338033
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1158796477
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc343f10cc40f1c3c400d
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec308cc2cf0b3020f373cdc0080c2
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033033b0cecf3b033
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1161996477
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc03430dc3c43f1003730d
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0c383c2cf0800e030b0c2c008302cc08cc2
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cf38033033b0ce0f3b033
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1171596477
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553294a452a24ca52914055006ca450001170ca04a8300036152a243652914002d22e40c2a0c0000a04000522e180000000006010628000180000a00010300000003281
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5432948cb01514a5232c0028d948ab01514a464e8054006c89b000b4a522ac0028d91522000b4a4548800032917162a254a52914054000030200014a45c58054329193a
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22903605829) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x529465283652948b291a45c01b00018000), (unpackWindows 4 3 5 0x15054180028000), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22903605829) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1174796477
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30dd6b4d000d575ad340034eaeb252a8c000dc540005a75715015801bad34aa300002810000000ca04002800050c000000006014628000180000aeb4eb000005a70281
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ad699b000a375a6cc00055d699b00013ab920c055006e99b0000eb5a66c0005ad33020000eb4e05800055c9302000d6b5ad3405500003020000eb4cc080028dd362a
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 867003213) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b3ad6abac375ad3abad39d5c01b80018000), (unpackWindows 4 3 5 0x15455180028000), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 867003213) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1177996477
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33700d0c3730d0fc73f1ccc40f1c3c400d
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2cf08f02030b0c230083020f373cdc00b302
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cf38033cc380cec33b033
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1181196477
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc343f10cc40f1c3c400d
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec308cc2cf0b3020f373cdc0080c2
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033033b0cecf3b033
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1187596477
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc343f10cc40f1c3c400d
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec308cc2cf0b3020f373cdc0080c2
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc03303fb0fecffb033
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1193996477
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c4fcc00c43313c30ff03030f3000c0c3033c0ccc
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00b302c0083cdcf34c02033430dcc3400d0fc73f1c0370cd
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0fb03e30fb33e3f0bcc2cf0b0c2fc080c2330bfc2
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300ccffefffbcfec3f8cfecffb033
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1203596477
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33618c55015c01c31540030e18c5500015bb605400056632812a8c000e0540035db0c252a8c0000a04002e2b350c000b8addaa000062b3180000000006014628000180000a00014300000003281
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18c62a6c0028e18abb0000d862a6c0005db0483015401c2a6c0004318a9b000a3855ca8000631530200010c566580003609302000d8c63154055000030200010c54c080554315bce
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875662421) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc6310c61b0c0e18c56f0c57159ddb000e15bb40018000), (unpackWindows 4 3 5 0x15455180028000), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875662421) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c117M : Machine 4 := unpackMachine4 1206796477
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5d637735f17abbb99d44015637735f3549800040c000000006010628000180000a0001030002bb99d44
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaf5ccc6f457aa00039b92af5ccc6f44a8300037159a0c0000a0400000032810001ccc4a066830003715
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722359812737) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd52637658880003b99896000a37658880540000302a4d801bb994002bb9f5e95eaeee7d7a69340000302
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd52637732ce934006ec9b000a37732ceebd006ea7201743773f9b57d0ddcfe62af401ba9c8054006ec9b
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626244487374) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085903461) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xddc773201b80018000), (unpackWindows 13 3 5 0x5d7a2af4bd5d7aa6a93d5d602ae93400a89a0c54180028000), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722359812737) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626244487374) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085903461) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1209996477
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd0c3730d033400d03c70f10fc700d
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83c2cf08fc2030b0c2cf37002cc08cc2
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc03303fb0fecffb033
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1213196477
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cdc0080cdc3343cdc03430dc3c43f1003730d
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe0ffb03eccf80fe0f0b3c2030b0c23308fc2
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf30fcf3f30ccf33300cf03330ccf33
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 3776396477
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccf033330cccc00200f340fcd00ccf00cdc03c400cdc00c400300c0c0300c003c40ccd
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f03cf03f3c3ff3c3fcccff300f3c33f3c0fccc3f30f3cc0cf3c33ccccf300fcc0ff3
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 8896396477
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2836464b400000032810000b70ca04a830003615000a0001030002c56e40c000000006010628000180000115b8600a830000281
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15128ca34c0028d915a3000b194568c05432328d30000c8adc5c0004a2b71701500000c08054322ba3a015128ae8e8054006c89b
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724312594733) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x251932328ca236462b7006c9456c8ac0018000), (unpackWindows 4 3 5 0x15054180028000), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724312594733) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 16576396477
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9e280001434a8300037152a0c0000a0678a00002810000000ca07bd9800ac5c076601bb1731428000180000000006010628000180000a0001033bd9806ec5c
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bde8dd79e901500000c0bbde81579e9003a375e7a41de8dd79e90762375f4d7bd88dd7d350762055f4d7bd88157d350022375f4d41de81579e9
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717103699733) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1debafaec7ef7aebebb1fbdeaafaec70000ebebb1c00ebafaec7000a375da8c00eaafaec7ecf0000e8e80003aed897015001bae6c1deaafaec7
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d98dd76e3ef66375db8fb3c006ebd30766055db8fbd981576e3077aebb633fbdebaed8cf077aabb633fbdeaaed8cf003aebb633fb3c000abd3
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3937327311) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070555257386) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6eb815700dc00280018000), (unpackWindows 11 3 5 0x1def41de801decf13c53bd983b3015054180028000), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717103699733) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3937327311) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070555257386) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 24256396477
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc03c400cdc03370031000c030300c03000f1
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33333f080333c0ccc0fc203f370fcd3000b0fc2
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30f3cc03f3c0fcf0cf3c3ccccf33033ccccf3
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03ffc3ff303fcf0ff333fcc03ff
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 10269228477
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f303800fc00b0fd0008c02c3c703103c4c0c00c0c3000c40fd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 23069228477
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f403100c0c303033031
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3308c0e00fc0c2c3f7002300b0c2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 7741228477
noncomputable def c126tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c126tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c0cc33330c3cc30c30c0c030030cc0c33c30c
noncomputable def c126tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c126tlll c126tllr
noncomputable def c126tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1300c400f1c03c4ccf1
noncomputable def c126tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd30cf400fdc03f4033d000f7003d300f7033d
noncomputable def c126tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c126tlrl c126tlrr
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c126tll c126tlr
noncomputable def c126trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008fcfdff3f4c002f33f43cfd033f70cfd333f73cfd
noncomputable def c126trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc2cc3080cc2c330bc0c20030b00c23030830c2
noncomputable def c126trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c126trll c126trlr
noncomputable def c126trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033cf33efccf800cfcc0f8333e0f30b3cc20c0fb333e
noncomputable def c126trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccff033c0ccfc333fcccf
noncomputable def c126trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c126trrl c126trrr
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c126t⟩
theorem c126tlll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlll.values = true := by
  decide +kernel
theorem c126tllr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tllr.values = true := by
  decide +kernel
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c126tlll c126tllr (by decide +kernel) c126tlll_closed c126tllr_closed
theorem c126tlrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrl.values = true := by
  decide +kernel
theorem c126tlrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrr.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c126tlrl c126tlrr (by decide +kernel) c126tlrl_closed c126tlrr_closed
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trll.values = true := by
  decide +kernel
theorem c126trlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trlr.values = true := by
  decide +kernel
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c126trll c126trlr (by decide +kernel) c126trll_closed c126trlr_closed
theorem c126trrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrl.values = true := by
  decide +kernel
theorem c126trrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrr.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c126trrl c126trrr (by decide +kernel) c126trrl_closed c126trrr_closed
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 9021228477
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031ffc0c0c00c7cf000c0c3033c0ff0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433dccf70f1ccc4f3103c703d
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cc23f0b0020ff73fd3ff4c02
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3c0cff3f8ffefffb0cf
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 10301228477
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf30f80cfcc0b0020c08f0203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 23101228477
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30f80ffcf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 10291636477
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c0fcf0333c00cf0c33c03cf0cc3c0c0f00c3c000f0000c03030c03c0f0f0
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100fc70031cf330fccc003c70ccc33330f0cc0c33330cc033303ccc
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f8c03e3000833fdccff4003ec0ff700fd00ff733f130fc433f1003f4c3fd
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccf3f33cf0cf0c33f30cf0f33c333ecccf8c33e00cfb033ef0cf8300f
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30ccc00), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 20531636477
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fcc00c40f10f333ccc330cccf330fcc
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ffb3fec0f80fec3f8c3f
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 23066036477
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f033b0cecc0b0020c08f0203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 23091636477
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc7fcc0f333cc3f30031
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffdc00b03e0ff73fdffc40fdc3f4ffd
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe0ffb3fe3ff8c3f
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 23094836477
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f030ccc00c0c303033ccc
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03e03fb0fe03f70fdcfc4ff1ffc7002
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 23098036477
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fecf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 24448436477
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffcf0f0020f0cfc303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 24704436477
noncomputable def c137tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0300f0ccfcc0ff30ffcc0cf30f3cc00f30000c03030c3cc03f30
noncomputable def c137tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c4ccf1003c700f1033c4ff0cffc303f0c33c33cf0ccfc330031
noncomputable def c137tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c137tlll c137tllr
noncomputable def c137tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f73cfdc33f4ccfdf33f400fdc03f4fcf10f3c73cf1ff3c40cfd
noncomputable def c137tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c203f0803c2c0f08c3c203ff70ffdff3f403fdc0ff4c002
noncomputable def c137tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c137tlrl c137tlrr
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c137tll c137tlr
noncomputable def c137trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0fc3ccf0cf3c3fcf0cc3c3f0f0c03c333f0bcfc2c0f0c33c3
noncomputable def c137trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcfcfcff3fffcffffc30c0ff3fc3f3f0c3fc33ff0c3f3f
noncomputable def c137trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c137trll c137trlr
noncomputable def c137trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3ffff3fc03ffc0ffc3cffcf3fcccff033ff0cfff33fcfcff
noncomputable def c137trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff03fff0fffccffcf3fffcffccfff
noncomputable def c137trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c137trrl c137trrr
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c137t⟩
theorem c137tlll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlll.values = true := by
  decide +kernel
theorem c137tllr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tllr.values = true := by
  decide +kernel
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c137tlll c137tllr (by decide +kernel) c137tlll_closed c137tllr_closed
theorem c137tlrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrl.values = true := by
  decide +kernel
theorem c137tlrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrr.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c137tlrl c137tlrr (by decide +kernel) c137tlrl_closed c137tlrr_closed
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trll.values = true := by
  decide +kernel
theorem c137trlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trlr.values = true := by
  decide +kernel
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c137trll c137trlr (by decide +kernel) c137trll_closed c137trlr_closed
theorem c137trrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrl.values = true := by
  decide +kernel
theorem c137trrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrr.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c137trrl c137trrr (by decide +kernel) c137trrl_closed c137trrr_closed
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 25088436477
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdc00bcfdc3f4cfd3ff40f1c3c4c0c00c0c3000c40fd
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1293252477
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cec003cc002003f700fd3033b3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2573252477
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c400f1fcf3333cc3cf3000310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000f3000800fdc03f4c0ce3ffc43ff1cffc4cff103fc70ff1f3fc7fff1
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 3853252477
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1c00c400f1fcf3333cc3cf3000310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000f3000b00fd00008c0cefffc73ff13ffc7cff1c3fc4cff10ffc400fd
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 7693252477
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0fc0c3f0f0fc03030000c0c030f00c003f0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4f3ccfc03033ccccf33f3cc
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff133fc7cff10ffc40ff1cc3c4f0f1fc3c70ff1
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003cc0cef0338c002fffc400fdc03f7c002
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 8973252477
noncomputable def c143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc303f030fc3c3f00c3c330f0000c03030cc0c003f0
noncomputable def c143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333ff03ffc3fff033fc3cff0fcfc00ff0c3fc03ff0
noncomputable def c143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c143tlll c143tllr
noncomputable def c143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff33cfcc0ff333fcc03f330fccccf30f3ccfcf30cfcc
noncomputable def c143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc7c33103cc70f3100cc70331c00c4c031f00c4c331
noncomputable def c143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c143tlrl c143tlrr
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c143tll c143tlr
noncomputable def c143trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff1003f43ff1cffc4fff1c3fc4cff1003c700f103fc7cff1
noncomputable def c143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff40ffdc3ff4cffdc0ff4c3fd303f7c0fd00ff7c3fd
noncomputable def c143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c143trll c143trlr
noncomputable def c143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3803cec0f38c3ce30008c0cecfff4fffdffff7c0ce
noncomputable def c143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f3c03cfc0f3c0fcfc003c00cfc3f38cfcef3f3b00cf
noncomputable def c143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c143trrl c143trrr
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c143t⟩
theorem c143tlll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlll.values = true := by
  decide +kernel
theorem c143tllr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tllr.values = true := by
  decide +kernel
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c143tlll c143tllr (by decide +kernel) c143tlll_closed c143tllr_closed
theorem c143tlrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrl.values = true := by
  decide +kernel
theorem c143tlrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrr.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c143tlrl c143tlrr (by decide +kernel) c143tlrl_closed c143tlrr_closed
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trll.values = true := by
  decide +kernel
theorem c143trlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trlr.values = true := by
  decide +kernel
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c143trll c143trlr (by decide +kernel) c143trll_closed c143trlr_closed
theorem c143trrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrl.values = true := by
  decide +kernel
theorem c143trrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrr.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c143trrl c143trrr (by decide +kernel) c143trrl_closed c143trrr_closed
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 10253252477
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000ff000b00fd30008c0cefffc73ff13ffc7cff1c3fc4cff10ffc400fd
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14093252477
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cec00fcc002003f700fd3033b3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 15373252477
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fcf3300310c0c733cc30f33c3cc0cf30f3cc
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcffc4fff1fffc7cff103fc70ff133fc43ff1
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f3033bc0ce000fc00ce0c3f730fd3000b00ce
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16653252477
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1705deb7ac06b517adeb01105deb7ac05c16f9deb01ad43e77ac04416f9deb00ad45eb7ac05c1601be660054006f998441601be6616628000180000000006010628000180000a0001030ad43e77ac0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5b3bd5a84056d6f56a1015b3bd5a860b30003795000a37cda84ad6cef56a10000000ca04a83000028182cc0000a04ad6deb74542b5af9dd151ad6be774546b5b7add150a830003795
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220122700) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11058df385e5c16000e0f9ad40df385e2b50000e0f910580003025c160000c09105800383e82e15bd6eb60b84ef5bad6a215bd6eb60b80df3bad6b5b5bd5a85a880df3bad6a213bd6eb40540000302
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6a217add75e0b85eb75d76a20f9dd75da88006f5cf82e001bd73e0b83e775d76a20000163d105d6f585e5c175bd6179705cef585e6b513bd6179105cef585e6b515bd617a0b8000058f
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582038988894) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744865355425) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6ef9deb7acef51be601bc0018000), (unpackWindows 14 3 5 0x20b835106b5a56b4056ae0b4416d6a0ad400a882cc54180028000), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220122700) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582038988894) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744865355425) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 21773252477
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1c00c400f13cf3033ccccf33f3cc0c030c3f0f0fc003f0000c03030c0fc3300c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3033bc0cec03f7fff1003f4c002cffc7cff10ffc70ff1f03c40ff133fc4fff1
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1325252477
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c70031003c4f3cc0cf3333ccfcf30300c30fc3c3f000fc00030300c03030c0fc0f00c
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03cc0fef03f8c002003f700fdf0008fff10ffc73ff133fc730f103fc70ff1f3fc7fff1
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 2605252477
noncomputable def c150tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc303f030fc3c3f00c3c330f0000c03030cc0c003f0
noncomputable def c150tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0f3fc03ff0cffc30ff03cfc3f3f003fc0cff0
noncomputable def c150tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c150tlll c150tllr
noncomputable def c150tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcc03f330fcc33f30f3cc0c03033ccccf33f3cc
noncomputable def c150tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff1003c700f103fc70031cff30ffccfff30c031
noncomputable def c150tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c150tlrl c150tlrr
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c150tll c150tlr
noncomputable def c150trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f400fdc03f4c0fd3ffc7fff1f3fc43ff1cffc4c03d
noncomputable def c150trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffd33ff7cffd0fff40ffdc0ff4c3fdf0ff70ffd
noncomputable def c150trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c150trll c150trlr
noncomputable def c150trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffec0ff8c3fef0ffbc0feffff4c002303f803fe
noncomputable def c150trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cf33ffbcffecc03f30cf
noncomputable def c150trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c150trrl c150trrr
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c150t⟩
theorem c150tlll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlll.values = true := by
  decide +kernel
theorem c150tllr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tllr.values = true := by
  decide +kernel
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c150tlll c150tllr (by decide +kernel) c150tlll_closed c150tllr_closed
theorem c150tlrl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlrl.values = true := by
  decide +kernel
theorem c150tlrr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlrr.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c150tlrl c150tlrr (by decide +kernel) c150tlrl_closed c150tlrr_closed
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trll.values = true := by
  decide +kernel
theorem c150trlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trlr.values = true := by
  decide +kernel
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c150trll c150trlr (by decide +kernel) c150trll_closed c150trlr_closed
theorem c150trrl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trrl.values = true := by
  decide +kernel
theorem c150trrr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trrr.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c150trrl c150trrr (by decide +kernel) c150trrl_closed c150trrr_closed
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3885252477
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fecc03cc002003f700fd303fb3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 7725252477
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40031c00c4f3cc0cf3333ccfcf33c00cf0fc0c00cc0fc000300c0c003f030fc0300c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f303fbc0fec000800fdc03f4c0023ffc43ff1cffc4cff103fc70ff1f3fc7fff1
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 14125252477
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fcf330031003c733cc30f33c3cc0cf30f3cc
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd3ffc7fff1003f43ff1c3fc4cff1f3fc73ff1
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ffc0fe0c0ff00fecc3f4c002003f8c0fe
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 15405252477
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c4f031003c7f3ccccf30f3ccc00c4300c30fc3c3f000fc000300c0c3f030c0fc033cc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303f303fbc0fefc3f700fd3c3f4c002fffc73ff13ffc7cff1c3fc4cff10ffc400fd
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 16685252477
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1115be77a445c56f9de911715806f998a45601be660ad43e77a44000a0001030054006f998000000006010628000180598a0000601115806f998
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a0c000de54a8300002818acc0000a0400000032815d28f9de91294a3e77a446a28f9de9122ba3e77a444528f9de910056806f44c
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823335410244) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b50000e2f8054000030244560000c097158000302452237ceeb57488df3bad000a37cda85a888df3bad8ae237ceeb69488df3bad
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa52201bd73e2b8800058f452201bd73d748806f5cf5d2837ce37a94a0df38de6a2837ce37a2ba0df38de452837ce379a88800058f
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823269923006) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2384512169877) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1be601bc0018000), (unpackWindows 20 3 5 0xa528ba5114a45746a294a45748a2918ae2d444056d22b5c5688acad400a88acc54180028000), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823335410244) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823269923006) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2384512169877) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 21805252477
noncomputable def c156tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0f0fc033f0ccfc303f0000c0303000fc0c3f0
noncomputable def c156tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccffc0fff0fffc3cff003fc30ff033fc03ff0
noncomputable def c156tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c156tlll c156tllr
noncomputable def c156tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc33f33cfcc0ff300fccccf30f3ccfcf330fcc
noncomputable def c156tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc700f1fff330031003c40ff1
noncomputable def c156tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c156tlrl c156tlrr
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c156tll c156tlr
noncomputable def c156trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fd303f7c0fd00ff400fdcffc4fff1fffc700fd
noncomputable def c156trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdf0ff40ffdc3ff7cffd
noncomputable def c156trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c156trll c156trlr
noncomputable def c156trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffe30ffbc3fe03ff803fe30008c0fef03fb03fe
noncomputable def c156trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30fff3ffb303f0c3fc33ff
noncomputable def c156trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c156trrl c156trrr
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c156t⟩
theorem c156tlll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlll.values = true := by
  decide +kernel
theorem c156tllr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tllr.values = true := by
  decide +kernel
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c156tlll c156tllr (by decide +kernel) c156tlll_closed c156tllr_closed
theorem c156tlrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrl.values = true := by
  decide +kernel
theorem c156tlrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrr.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c156tlrl c156tlrr (by decide +kernel) c156tlrl_closed c156tlrr_closed
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trll.values = true := by
  decide +kernel
theorem c156trlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trlr.values = true := by
  decide +kernel
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c156trll c156trlr (by decide +kernel) c156trll_closed c156trlr_closed
theorem c156trrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrl.values = true := by
  decide +kernel
theorem c156trrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrr.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c156trrl c156trrr (by decide +kernel) c156trrl_closed c156trrr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c157M : Machine 4 := unpackMachine4 23085252477
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fecc0fcc002003f700fd303fb3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 77260477
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 141260477
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 205260477
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c03b0fd3fc7ff103f4002
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 269260477
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 397260477
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f13033c0c00c303030c0ccc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fdc00b00e3fc7ff1f3c43f1cfc40fd
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 461260477
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 525260477
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c03b0fd3fc7ff103f4002
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 717260477
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0380fdcfc4ff1ffc70fd
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 845260477
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c02c0380fdcfc4ff1ffc70fd
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 909260477
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c03803330cf0fd3fc7ff103f7002
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1037260477
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c03bff10fc73f13fc40fd
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1101260477
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0380fdcfc4ff1ffc70fd
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1165260477
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303030031
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33030b0c2c03b0fdffc403d03f7002
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 285260477
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303030031
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300f002ffc40fdc3f700e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 541260477
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd274b6840003b31b99000cc74b684aa300038952a8c0000a040000003281015401c6e6406db98ecc8002f276691006d818ecc82aae000e9100000000180518a0000600002800050c002ec76691006dba4ecc8
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2f2731d4caab800c753002ec731d4c00049d240305e8e93999800031d2403000ac749cac17a018e6660154063a578000398e95e55e8000183800349d98ed01540000c080003a483020000e93a45817a398e666
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 857577709) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93b2c7664e931d2749ce6380c749cc639800300018000), (unpackWindows 7 3 5 0x555c00b80aa2a8c00180028000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 857577709) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 925260477
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cf0fd3fc7ff103f7002
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1181260477
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa30000281bd300000a0400bc9f2a6c002ec7ca9b2f4bb1f2a6cbd2f27ca9b0aab8003a44bd2e000e9129828000180000000006014628000180000a0001432f4b800ca6c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5e801c6f8417a019bbe1bd30c7cb6f6f4c49f2dbd05e801c6f8400331f2da5000d27cb6940550071b992a8c000e256f4c00038950000f96ee66f4c000cdbd
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x297a3e4fc4a0154063e57a97a018fc4aa5e800030c817a018fc4a05e8f93f12957a000060ea5e80001838055000030205e8f96ef8697a3e5bbe10000f924c080003e4f916
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f27c9f4ef4bc9f27d3bd2e0031f4c00bb1f27d3bd2ec7c9f4c00049f2483000ac7c9eac17a3e4f95ea5e8063e5780003e4f95ea5e8f93e578aab800c7d3
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101470239070) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2850249358305) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127c98f93e4f031e00300018000), (unpackWindows 10 3 5 0x2f4c5e972aae005e97a02f4015455180028000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101470239070) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2850249358305) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 109260477
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f13033c0c00c303030c0ccc
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fdc00b03e3fc7ff1f3c43f1cfc40fd
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 173260477
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f002c0f80fdcfc4ff1ffc70fd
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 237260477
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f002c0f80fdcfc4ff1ffc70fd
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 301260477
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f8003c00f0fd3fc7ff103f7002
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 429260477
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c030c0c00c0c300030ccc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03000b002c0f80fdcfc4ff1ffc70fd
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 493260477
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f030ccc00c0c303033ccc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fdc00b03e00f703dcfc4ff1ffc40fd
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 557260477
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0fb0fd3fc7ff103f7002
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 877260477
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00bc02c0f80fdcfc4ff1ffc70fd
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 941260477
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30cf0fd3fc7ff103f7002
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1069260477
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f103330cc00c0c303030ccc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00803ec0f80fdcfc4ff1ffc70fd
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1133260477
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf002c0f80fdcfc4ff1ffc70fd
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 573260477
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33030cccc3303ccccc030330c000c030300c033330c
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f403f1c0fc4c3f1033c70cf1003c700f1303c4ccf1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333083302ccc08c0c200c0b0302003f700fd30008c302
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f0cc33330c3cc30c30f30c300cfb033e30cf80cc3
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1213260477
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x365f3da5000cd7cf6940034df3da5015401c6e6400000032812a8c000e2540003e7bb99002f97ce9b000bb5f3a6c002f37ce9b0002800050c0000000060146280001802aae000e910aa30000281
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbe5f97d3002ed7e5f4c00bcdf97d3000ad7cdeac0004df3483000197cd20caab800d7d3015406be77817a3e6fcce05e8fcbf3380003e6f9960000f9a4c0957a000068e05e806bf3380003f2f9de
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcbf337e5afce5f39be6d7cdf97be6f035e00340018000), (unpackWindows 6 3 5 0xaab8017015455180028000), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 468477
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2c3f70020f080f1c3c4c0c00c0c3000c40fd
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 67676477
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f400e03c70cc00c4c0c00c0c3003330f1
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 70876477
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f400e03c70cc00c4c0c00c0c3003330f1
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 74076477
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f002c3f4002003b0f100c40f1033003030c0c0cc3300fd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 77276477
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c00ec3f7002000f0f100c40f1033003030c0c0cc3300fd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 83676477
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70cc00c40f13033c0c00c303030c00cc
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f002f3c40fdc3f400e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 86876477
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f00203f70fd00380f100c7031033003030c0c0cc3330f1
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 90076477
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f002c3f4002003b0f100c40f1033003030c0c0cc3300fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 93276477
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c40cc00c0c3030330cc
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c003c3f7002003b003
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 99676477
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f403e03c70cc00c4c0c00c0c3003330f1
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 106076477
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c40cc00c0c3030330cc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0cc0203f70fdc00803e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 109276477
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70cc00c40f13033c0c00c303030c00cc
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3c00803ef3c40fdc3f4c03
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 118876477
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f403e03c70cc00c4c0c00c0c3003330f1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 122076477
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f403103c70f130300cc00c0c3000330cc
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3c30803e000b00203080c3
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 125276477
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c33003103c4c0c00c0c3000300cc
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0c03ec3f4002c0080c3
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 128476477
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c3f70020f0c0f1c3c4c0c00c0c3000c40fd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 195676477
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0ce000b002c3380fd03c70f1303003030c000c00c70fd
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 198876477
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c300380cec33b0c3
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 202076477
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0cec00800ec33b0fdc3c40fd00c403030c0c0c03c4002
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 211676477
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c430f1cc3c4f0f1c00c400f1ccc30f30cfcc3300f1
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000b003d003f700fdcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0c03c3c0f0cc3c3c0338c0c3f030b000e0033bc0c3
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 218076477
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0ce0c0b3023c0b0ce
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 221276477
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30800203f70fdc0080f1c3c4c0c00c0c3000c403d
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3030f0c30f0c303cc0c003033b0cec00cf03
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 227676477
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3fb00203f83c303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 234076477
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef008c3e03f83c3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 246876477
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f103c70f133c4cccf330c0c00c0c30f030031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c3f83c3cf0f002c0f80fd3fc7ff1c3f40fe
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 250076477
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe0f0b3c23f0b0fe
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 253276477
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3fb00203f83c303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1536476477
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cfc3033c3c3000b002cf0c0fd03c70f1303003030c000c00c70fd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 2816476477
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033f3c3030f0c30f0cfc3
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 7936476477
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c430f1cc3c4f0f1c00c400f1ccc30f30cfcc3300f1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000b003d003f700fdcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033fc3c3c003c00cf00f0f03c3f0308c0c3f030cc3c3
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 10496476477
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cfc3033c3c30c0b3023c0b3c3
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 14336476477
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0020f0cfc303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 15616476477
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0f0fdc00b3c330f40f1c3c4c0c00c0c3000c40fd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 23296476477
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c30f0b3c23f0b3c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 384476477
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf40ca04002b6326a82a8c0000a040000003281000a0001430002b5e850c0000000060146280001800000d7a06000028df26a8
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5549b1953015526be88800049af403015401be46caaa464d8bd0000f935e54000464d7952aa8f9362f40550000302
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949760917) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b190df2936326bc037c64d7c9ad7a00018000), (unpackWindows 4 3 5 0x15455180028000), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949760917) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 8128476477
noncomputable def c223tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33003cc03330cccc0f330c0cc0c330000c0303000cc3c330
noncomputable def c223tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f00f3c030f0cc3c0f0f0cfcc0ff3033cc3cf300fcc3ff30
noncomputable def c223tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200496) c223tllll c223tlllr
noncomputable def c223tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c0303ff0cffc0fff0ccfc0f3f03f3c3fcf00cfc3f3f0
noncomputable def c223tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0cf3c33f30c03c330f0c0cc33330cc0c30c30cf0c30f30c
noncomputable def c223tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c223tllrl c223tllrr
noncomputable def c223tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c223tlll c223tllr
noncomputable def c223tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333313ccc4c331f0cc43331c00c40331cfc30ff0cffc330331
noncomputable def c223tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1033c4ff31ffcc400f1f3cc43f3103cc70f3133cc73f31
noncomputable def c223tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c223tlrll c223tlrlr
noncomputable def c223tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033d30cf4003dc00f4033dcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c223tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3d3fcf4cf3df3cf43f3dfccf40f3d0ccf7333d3ccf70f3d
noncomputable def c223tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c223tlrrl c223tlrrr
noncomputable def c223tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c223tlrl c223tlrr
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c223tll c223tlr
noncomputable def c223trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfd00ff43cfdcf3f4fcfdc33f4ccfd003f700fd033f7ccfd
noncomputable def c223trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffd0fff40ffdc3ff4cffdccff4f3fd30ff7c3fd0cff7f3fd
noncomputable def c223trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c223trlll c223trllr
noncomputable def c223trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc2f330bc0c20330b0cc20030b00c23fff7fffd30008c0c2
noncomputable def c223trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030fcfc20030f00c303f0b0fc2c0f08c3c2f0f08cfc2
noncomputable def c223trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c223trlrl c223trlrr
noncomputable def c223trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c223trll c223trlr
noncomputable def c223trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c3f0f0ffcc300f0f03c30f30f3cc3c330cccc3f330cfcc3
noncomputable def c223trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc3fff0fcfc30ff0f3fc303f0f0fc3ccf0cf3c3fcf0ccfc3
noncomputable def c223trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c223trrll c223trrlr
noncomputable def c223trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3ffccf00f3f03cf0f33f3ccfc333ccccff333cfccf
noncomputable def c223trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfccf3cf3cffcf3ccfcf
noncomputable def c223trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13263) c223trrrl c223trrrr
noncomputable def c223trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3279) c223trrl c223trrr
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tllll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllll.values = true := by
  decide +kernel
theorem c223tlllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlllr.values = true := by
  decide +kernel
theorem c223tlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200496) c223tllll c223tlllr (by decide +kernel) c223tllll_closed c223tlllr_closed
theorem c223tllrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllrl.values = true := by
  decide +kernel
theorem c223tllrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllrr.values = true := by
  decide +kernel
theorem c223tllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c223tllrl c223tllrr (by decide +kernel) c223tllrl_closed c223tllrr_closed
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c223tlll c223tllr (by decide +kernel) c223tlll_closed c223tllr_closed
theorem c223tlrll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrll.values = true := by
  decide +kernel
theorem c223tlrlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrlr.values = true := by
  decide +kernel
theorem c223tlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c223tlrll c223tlrlr (by decide +kernel) c223tlrll_closed c223tlrlr_closed
theorem c223tlrrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrrl.values = true := by
  decide +kernel
theorem c223tlrrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrrr.values = true := by
  decide +kernel
theorem c223tlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c223tlrrl c223tlrrr (by decide +kernel) c223tlrrl_closed c223tlrrr_closed
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c223tlrl c223tlrr (by decide +kernel) c223tlrl_closed c223tlrr_closed
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlll.values = true := by
  decide +kernel
theorem c223trllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trllr.values = true := by
  decide +kernel
theorem c223trll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c223trlll c223trllr (by decide +kernel) c223trlll_closed c223trllr_closed
theorem c223trlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlrl.values = true := by
  decide +kernel
theorem c223trlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlrr.values = true := by
  decide +kernel
theorem c223trlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c223trlrl c223trlrr (by decide +kernel) c223trlrl_closed c223trlrr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c223trll c223trlr (by decide +kernel) c223trll_closed c223trlr_closed
theorem c223trrll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrll.values = true := by
  decide +kernel
theorem c223trrlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrlr.values = true := by
  decide +kernel
theorem c223trrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c223trrll c223trrlr (by decide +kernel) c223trrll_closed c223trrlr_closed
theorem c223trrrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrrl.values = true := by
  decide +kernel
theorem c223trrrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrrr.values = true := by
  decide +kernel
theorem c223trrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13263) c223trrrl c223trrrr (by decide +kernel) c223trrrl_closed c223trrrr_closed
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3279) c223trrl c223trrr (by decide +kernel) c223trrl_closed c223trrr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 23488476477
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc333f03f3c033f03cfc0f0f00f3c030f0000c03030cc3c33cf0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f103cf43f31c3cc4cf31003c4c3310ccc403310c0330031c0cc40f31
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc2c3f083ffdc3ff4cffd30008c3fd0cff403fd003f700fdc0ff40ffd
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc3f0ccfc30ff0f03c330f0cccc30330f0cc300f0c0fc3
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 515676477
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f43f1cfc40f13f30031c3c4ccc30300cc0fc003030c00f000303cc
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3ce033b0cecf3830e003b00ecc08002c0083023c0b30e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 518876477
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fd00f43f1cfc40fd03c4fcc00c4c0c00c0c3033330f1
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0c3cf380c30f0c30ecc38f020c0b302c03b0ce
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 522076477
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303030fcc
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08002c00b0fdcfc403d03f43fd
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c227tll c227tlr
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0c30f3b3cec30c0ce0c3b30e0038f0203083c2c03b0ce
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 525276477
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc400fdc03c403f1c0fc730ccc00c4300c000c030300c33000f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0cc00ec000c03c333c083f02300080f02c3c0b3f02
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 531676477
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4636a536910aed814da4446360536910aeda94da44000a0001030002c6d240c00000000601062800018000011b48600aed8003a44
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x570071dd90000000ca040005a432812a0c000e25518da94a6d02bb60529b4118d814a6d02bb6a529b40a830000281
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750948230864) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b63672276e800014380003636916000a38d9c88a8c294d8ed2a30a6c7764057014d8ed015ca5363b40540000302
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5429b1b630150d8db1280540071b1b000aa6c6ceddba294a536c6e800294d9dba014a536c6e805294db1ba294a536
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042793862454) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23397604825) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8da36929b100e2a5340a6a94a029400280018000), (unpackWindows 8 3 5 0x4636576ca8c00ae015054180028000), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750948230864) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042793862454) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23397604825) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 538076477
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc403d0cf70f10cc733103c43f1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b3023c0b0c2c008c020ff73fd0008302
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0f3ce0c3b30ec3380c3
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 541276477
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff433d03f70fd0fc73f1ccc40f1c3c403d
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3c2003b00ecc08f02c008c020c0b0c2
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3300cf03cf38003c00c0c3
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 547676477
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0fc40f1c3c73f13f30c0c3330cf000c0c303fc0031
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f3feccfb0fe0f0cf02c0f8302cff7002cc0833e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 554076477
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f13330fcc00c0c303030031
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c0203f70fdcff7c02
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ec3f833eccf8f3ec0f8c3ef308fc2ff0bc3e
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3fff8cc3f3fb3fe3ffbcc3
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 557276477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc400fdc03c403f1c0fc730ccc00c4300c000c030300c33000f1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0cc03ecc00c03c333c083f02300080f02c3c0b3f02
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 563676477
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6eedafb4c01bb8dbed30b0e8003b4c01ba06bed3006eb5afb4c000a0001430002cf1550c00000000601462800018000013c54600002cf1b7a8
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x335f3ea1000db7cfa8400062a32812a8c000e654000636f99501bb8db5f60aa3000028101ba06b5f6006eb5ad7d801bbb6b5f600000003281
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 759806613464) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e78a96000a39e20a80003e683020000f9e0c0a1db000068e000cd6be7d40036daf9f5000cd7cfb840036df3ee1016006be7d40550000302
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad7cf10c0006df3403015401cf06c00035f3c1b376d8db5af8ddb4f1b6be376c06b5af8ddb35ad6be376db6b5af80553e78dd6
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 952140617406) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23622794977) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4f1b7cf13c576f9b5f300e78dbf6d7b5af035f8db76d6b5ad035a00340018000), (unpackWindows 8 3 5 0x2c3a037405800aa2a8c00180028000), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 759806613464) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 952140617406) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23622794977) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 566876477
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f1c0fc4c3f1cc3c700f10c3c403f1c00c430cccc330300c000c030303c03000f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3c3c0f0cc3c3300fb3f023fc0803c3f3c0b0f0233c0bc002c03f4c00203c083f02
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 570076477
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fdcfc403d03c70f10fc703d
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0c2330b3c2cc08f02cff70020c080c2
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c30cfb33ec3fb0c3
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 573276477
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f433d03f43f10cc40f1c3c73f1
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec30b3c2c0fb302cff70020c08f02
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3c3fb3fe030ccc3
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1856476477
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa830003695ca2c000e2d400c8e324542a0c0000a040000003281001c36caaa00070e32aa8000000006010628000180000a000103000c8db2454
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x194007195b00011929d9c054006d91b000a36c948c00c8e32523065001b6d281940071b4a000119572e728b00038c501500000c08000364a717
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56974521) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7190db200e201b40018000), (unpackWindows 6 3 5 0xc8328015054180028000), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56974521) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 3136476477
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80df57dd0000000ca04aa30003795002037caec410b806fac8000000006014628000180000a0001430aa30000281
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfabf10c055006f91b000a37c98ac00055f84030000842100c00061084030000fc2100c0003e4c817
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afc0df51be4fabc037bf08c21084200018000), (unpackWindows 5 3 5 0x10015455180028000), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 8256476477
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29c32812a0c000da5516ab66d9c02a0c0000a040000003281000a0001030002c14e40c0000000060106280001800001053860116a806d9c0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150d9b616c054006d81b000a36c148c002cdb052301500000c08054360ab3a2a2d36c2aa4a8b0db36d52a2d36cdb54000360a717
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724521650857) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26d98db39b6036c20a7366d00dad8280018000), (unpackWindows 5 3 5 0x1516015054180028000), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724521650857) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10816476477
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcf955f7400000032812a8c000de540033e4cbc101ae37caac006bd5f2ab0000000006014628000180000a0001430aa30000281
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df262b0000f93205c055006f91b00012abe46c0003e4840300012640c0800021084030001242100c00055f2403
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf956af90df2955e01bdf263e48921084200018000), (unpackWindows 5 3 5 0xaa2a8c00180028000), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c288M : Machine 4 := unpackMachine4 1142876477
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccfc33033ccccf33f00c000c030300c030f0cc
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4f0f1c00c400f1c03c7f0f1
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd3ffc7fff1003f43ff1c3fc4cff1f3fc73ff1
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcf03f330fcfc0fef000bc03e303f803f3
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1155676477
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03c70f103f40cc0f3000c00c0c303030031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff30f3b3ce0fccfc200383c2000b002cf080ce
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1158876477
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f403100c0c3030300f1
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf383f3cfccfc2c0083c2cf083ce
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1162076477
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd00080fdc3f43fd00c40f100c0c3030330f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3ce0fcf3f300380ce0f0b3c23f083ce
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1171676477
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5536b5ac52a24dad6b14055006dac50001170ca04a8300036952a2436d6b14002d62e40c2a0c0000a04000562e180000000006010628000180000a00010300000003281
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5436b58cb01515ad632c0028db58ab01515ac64e8054006d89b000b5ad62ac0028db1522000b5ac548800036b17162a255ad6b14054000030200015ac5c5805436b193a
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907935429) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b56d6a36d6b58b6b1ac5c01b40018000), (unpackWindows 4 3 5 0x15054180028000), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907935429) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1174876477
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c73ff00c03333f0000c030300cfc03ff0
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff700fd00ff700f1c3cc4cf31003c400fd
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0b0fc233f08c00203ff70ffd33ff40fc2
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf0ff333fccc3f3c3f3803f3c0fcc0ff3
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1178076477
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdcfc70f10fc40fdc0c4fcc00c4c0c00c0c3033300f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cf3b0ce0f383f33f083c2cf0b30230083023c0b00e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1181276477
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fdc0080fdc3f43fdc0f433dc3c43f100f733d
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce0f3b00ecc380ce0f0b3c2030b0c23308fc2
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf30fcf3f33ccc0f330cc333cccf0f3
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1187676477
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff40f1c3c40fd3330fcc00c0c303030031
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3fecff83f33f0b03ec0083c2cf0b0fe
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1194076477
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0083c2cff70fd0ff7002c3c703103c4c0c00c0c3000c40fd
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfcfcfe0ffbc3e3f0bfc233fb3fe
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 1203676477
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33639cd5015c01c73540030e39cd500015bb625400056632812a8c000e2540035db1ca52a8c0000a04002e6b350c000b9addaa000066b3180000000006014628000180000a00014300000003281
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19ce6a6c0028e39abb0000d8e6a6c0005db1483015401c6a6c0004739a9b000a38d5ca8000673530200011cd66580003629302000d9ce7354055000030200011cd4c080554735bce
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879992021) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce731ce5b1c8e39cd6f1cd7359ddb100e35bb40018000), (unpackWindows 4 3 5 0x15455180028000), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879992021) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 1210076477
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f403100c0c3030300f1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfccfc2c0083c2cf083fe
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1213276477
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f403100c0c3030300f1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfccfc2c0083c2cf083fe
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 8896476477
noncomputable def c301tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff30c3cc0cf30000c0303003cc3cf30
noncomputable def c301tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4ff0cffc330031f3c303f0c03c330f0c33c333f0c
noncomputable def c301tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c301tlll c301tllr
noncomputable def c301tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4fcf1ff3c400fdf33c43cf1033c70cf1333c73cf1
noncomputable def c301tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fd3f3f7fcfd00ff43cfdc33f4ccfdf33f73cfd
noncomputable def c301tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c301tlrl c301tlrr
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c301tll c301tlr
noncomputable def c301trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f080fc2c3f08cfc2c0f08c3c2c3ff4c00200f0bc3c2
noncomputable def c301trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcff3f303fcf0ff30cfcf33f3c0fccc3f3f0fccf3f3
noncomputable def c301trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c301trll c301trlr
noncomputable def c301trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cffffcc03cf0ffcf3ff33ffcf03cf
noncomputable def c301trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c301trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c301trrl c301trrr
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249843) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c301t⟩
theorem c301tlll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlll.values = true := by
  decide +kernel
theorem c301tllr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tllr.values = true := by
  decide +kernel
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c301tlll c301tllr (by decide +kernel) c301tlll_closed c301tllr_closed
theorem c301tlrl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlrl.values = true := by
  decide +kernel
theorem c301tlrr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlrr.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c301tlrl c301tlrr (by decide +kernel) c301tlrl_closed c301tlrr_closed
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trll.values = true := by
  decide +kernel
theorem c301trlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trlr.values = true := by
  decide +kernel
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c301trll c301trlr (by decide +kernel) c301trll_closed c301trlr_closed
theorem c301trrl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trrl.values = true := by
  decide +kernel
theorem c301trrr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trrr.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c301trrl c301trrr (by decide +kernel) c301trrl_closed c301trrr_closed
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249843) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 24256476477
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f403100c0c3030300f1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfccff30ffcfc2c0083c2cf083f3
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 179868477
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fcc3030cccf333fcc
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fec00803ec0fb0fe
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1408692477
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000f000f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 2688692477
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000f000f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3968692477
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f0000f00033030800023000bc0c200334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 5248692477
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000f000ff0308c00230308000300334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 7808692477
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0cc0c330f0cc03030000c0c030f00c00330
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1000c400f1c03c4f30cfc030330cccc33f30c
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c308tll c308tlr
noncomputable def c308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1f33c43cf1cf3c70cf13c3c7f0f1033c4ccf1
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003fc0c2c000fc0020033700cd30008c0c2
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trl.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 9088692477
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c33030c30c30300c3ccc3f33000c30333030cc3c33000cc000300c0c33030c0cc33330
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1c03c40cf1f30c70c31330c400f1f00c70031300c7f30cccc30f30c000c40c31
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccdf33343ccdc3337c0cd03334cccdc0337fcf1003373cf1f33c43cf13f3c4c0cd
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030fc003c030fc000cccc2f3308000f03308c0c2f030800c2ff334c002c030b0cc2
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 10368692477
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000f000f30308c002f000bc0c200334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 11648692477
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c400f1c03c400313cc33f30cc00c4330cf0cc0300cc0cc000300c0c0033030cc3330c
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f3000fc003f0308c0023030b000300334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 14208692477
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000f003f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 15488692477
noncomputable def c313tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c33c3300c030030c00cc30330000c030303c0c0c330
noncomputable def c313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c43031003c4f30cf0c30330cccc33f30c
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c313tll c313tlr
noncomputable def c313trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3f3c7fcf1003343cf1c33c4ccf1f33c73cf1
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003ff030b0003000ff00c2cc334c00200308c0c2
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c313t⟩
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tll.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlr.values = true := by
  decide +kernel
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trl.values = true := by
  decide +kernel
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 16768692477
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c400f1c03c400313cc33f30cc00c4330cf0cc0300cc0cc000300c0c0033030cc3330c
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003fc000cc00330308c0020c00bc0c200334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 18048692477
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x37154bbecd056d52efb3415b533becd08c54cefb34371533becd08c552efb340002800050c2a8c01cba81e82800018000000000600c8280001807d8a00006015478072ea0
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3ec0000a0400000032812ab601c95d14640000281a3d00000a06318cbbe564dc632ef9593718b3be564551e01cbb62318b3be56456e2cef95915b8cbbe564
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462302199512) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa83977cf76aa0e5df3d2ab7df662a62aa019df3ddaa80677cf6318f7d98a9dc63df662a68fb00039155190000e4568f40003915015439776655b8f7d98a9
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa80031fde2aa00727f7daa80001e3d5478000b33551e000ed2f7150e5da7a2a8c000100f715019da7a56d4000e92a315019da7a8c5439769e95478000403
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2816156370445) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x977ccef872e819d00e400300018000), (unpackWindows 17 3 5 0x155ba3edb5522aa2b71dc6318c5547ab6adc5518a805551e8519055180028000), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462302199512) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2816156370445) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 21888692477
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c400f1c03c7f30cccc30f30c000c7300cf0cc0300cc0cc000300c0c0033030cc0330c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ff030b00033000800cdc0334c0c23f3c43cf1cf3c4ccf1033c70cf1f33c7fcf1
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 23168692477
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000f003f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 24448692477
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1003c700f10c3c7f30c0cc33330c3cc300031
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00373cf13f3c7fcf1333c7ccf1fc3c40cf1c33c43cf1
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003fc000cc0c3f030cc0c2c0334c002f000bc0c2
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 128708477
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0c3030300f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030f302000b0020c08f02
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 128716477
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0c003c3370020c0c0f1c3c4c0c00c0c3000c40cd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 179948477
noncomputable def c321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fcc00c40f10f333ccc330cccf330fcc
noncomputable def c321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c321tll c321tlr
noncomputable def c321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300200fb3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c321trl c321trr
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tll_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tll.values = true := by
  decide +kernel
theorem c321tlr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tlr.values = true := by
  decide +kernel
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c321tll c321tlr (by decide +kernel) c321tll_closed c321tlr_closed
theorem c321trl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321trl.values = true := by
  decide +kernel
theorem c321trr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321trr.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c321trl c321trr (by decide +kernel) c321trl_closed c321trr_closed
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 24448756477
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff3c3000c3c33f0f0fdc3c40fd00c403030c0c0c03c7002
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 131972477
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdcfc4ff1ffc70fd
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cec00800ec03b0ce
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 135172477
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cefff7002c03b0ce
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 138372477
noncomputable def c325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc0f333cc3f30031
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c325tll c325tlr
noncomputable def c325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cec00800ec03b0ce
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tll.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tlr.values = true := by
  decide +kernel
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325trl.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325trr.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 147972477
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c1b06a82aa601bd550aa980706a82a8c01bea80002c1af6a8000af6c1aa0002800050c000af6bd4300003daf18000000000600c828000180000106bc600002c1af50c
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55360d83e2a8c000100c05535ed83e01540000c09535000383e015438360f8000360d795015437d666546400037950000000ca0400035e32810000d7b5e540550e0d7cd
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1401233080961) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x106c1ed80070835ef6bc037b60d1c1ad7b40018000), (unpackWindows 6 3 5 0xaa980aa519055180028000), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1401233080961) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 151172477
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc7331ff300310f333cc3f30c31
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ce0f3b3cec00b00ecff4ffdfff40ce
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 154372477
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cc3c03f000c0c3003c33f0
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff100c40f1cf30fccff330f1
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08c02f0083023ff7ffdc3f43fdcff7002
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f003030f0c30f3b3cec0380cec338003
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 157572477
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70313f33fcc00c40f1
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefff7002c03b3fd03f70fd0ff4ffd
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc030f3b3ce000fc03
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 163972477
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c403103c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 167172477
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c4c3103c4fccf3303cccf33fcc
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f40fdcfc4ff1ffc70fd
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f83fecffb03efff700200f80fe
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 170372477
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f13f33fcc00c43f1
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc02c0f8c3efff70020ff73fd3ff4c02
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000c3fec3f8cfef3fb3fe
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 179972477
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fcc00c73cc3333ccc0f30fcc
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fefff7002c0fb0fe
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 183172477
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7fcc0f333cc3f30031
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fefff7002c0fb0fe
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 189572477
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1ff300310f333cc3f300f1
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffdc00b03e0ff73fdc0f40fdc3f4ffd
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc30ffb3fe000fcc3
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 131980477
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 135180477
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 138380477
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c03b0fd3fc7ff103f4002
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 141580477
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 147980477
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x51b60031f40002becfa4c000ac7ce930058d98fa4c2ab2c63e930002d98fa4c2ab3663e930002b18fa4c0162063e930aac818fa4c51b6000e9300000000180320a0000600002800050c000a063e930058b18fa4c
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e732810000c7cca0400059f328151900000a04002becc7d0000ac7d9f40000000328101636631f40aacb18c7d0000b6631f40002b18c7d001620631f40aac818c7d00162c631f40aacd98c7d0
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672712656) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16806318f8b1a000c63e566800318f8dba000060e2a8c063e7b40550000302016800318f8002b18f9c52a8c01cf684002b1f38a90000c7ce654000318f9950001663e6540003ecf9950154c7cf264055318f9e5
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa300004030168c63ed3805a598fb4e0168c7d98f8b1a3ecc63e5668fb318f805a018fb4e566966318f805a598c63e2c6966318f8b1a318c63e566806318f805a318c63e5668c6318f805a3ecc63e
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762895189566) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1401233095061) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x31f663e6fb3ecc7b18f031efb32cc6318c031800300018000), (unpackWindows 8 3 5 0x51b6556405880aa519055180028000), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672712656) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762895189566) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1401233095061) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 151180477
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330c0c3333cf000c0c30f0c3ff0
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c31ff3003130c4f31
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c341tll c341tlr
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cecf3b0023ff7ffdc0383fd33f7cfd03f73f13fc7ff1c3f73fd
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 154380477
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303030031
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f00b00e000f002ffc40fdc3f4c02
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 157580477
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f13333ccc00c0c303030031
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c038003300f0fd3fc7ff103f7002
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 163980477
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0f80fdcfc4ff1ffc70fd
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 167180477
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c403130c70f13f30cccf333c3000c0c303033fcc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8003c0fbffdc00b0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 170380477
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003300b03e000f0fd3fc7ff103f7002
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 173580477
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c00b03e000c0fdcfc4ff1ffc70fd
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 179980477
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1ff33ccc3f300313030ff0ffc0cf000c0c30f3c0ccc
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8003c0fbffdc00b0fecff70fd0ff7ff1cfc4ff103f4ffd
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 183180477
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c403103c70f1f030ccc00c0c303033ccc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f7002c0fbff10fc73f13fc40fd
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 189580477
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f030ccc00c0c303033ccc
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f002c0f8003c0f40fdcfc4ff1ffc70fd
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1408788477
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4c0c00c0c300030031
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c003033f3c2000b0020f08fc2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 2688788477
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf000c00f033f3c2030b0c20f08fc2
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 5248788477
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033cfc20f0b3c2000f0fdc3c40fd00c403030c0c0c03c7002
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c354M : Machine 4 := unpackMachine4 7808788477
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c430f1cc3c4f0f1000c400f1ccc30f30cfcc3300f1
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000bfcf1003f700fd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033f0003c003c00cfc0f08c3c23030bc0c200f0bc3c2
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 10368788477
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203f70fd00080f1c3c4c0c00c0c3000c403d
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3003f3c23f0b0c23c080c20f08003
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 11648788477
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40fdc3f403100c0c3030300f1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cf03033c303cf08fc2000f303
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 14208788477
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff000c0ffcf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 18048788477
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fffc20f0b3c23f08003
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 23168788477
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff000c0ffcf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 24448788477
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40fdc3f403100c0c3030300f1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c3cf08fc2000f3c3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 128796477
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0c003c3f70020f0c0f1c3c4c0c00c0c3000c40fd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 384644477
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf1f3c7002f0300f100c303030330f1
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 499868477
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fcc3030cccf333fcc
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc3343cdcf37ff10fc73f13fc40cd
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fec00803ec0fb0fe
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 3008692477
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1300c7f30c000c7330cf0c30330c3cc33c031
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf334fccdf33370ccd333343ccdf033700cd30337fcf1cf3c4fcf1003340ccd
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f030f0003fccc2c000f000fc330bc0c20330b00c23000800c230308ccc2
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4288692477
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c400f1c03c70cf1300c40031c00c4f30c0cc33330cfcc33c031
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x23f337fccd0f334cccdf33373ccd03334c0cdf033400cd3f3c7fcf1c03370ccd
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f030f0003c0003c000f000f333080cc2c3308c0c20030b00c2f030bccc2
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 5568692477
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c3cf080030c0c3c3
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 8128692477
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f3033c0ff00cc333000c303030c0f30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4331ccc40f1fc300310c3330c3c33031
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b3cdc00b3023337ccdf3c40cdc3343cd
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0c0c0c30f0b3c2000c3c3
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 9408692477
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c3cf080030c0c3c3
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 10688692477
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c30cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c0c43313c33f0c00c7331
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0020c0b3020f373cdc334ccdf334002
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0c0c0c30f0b3c2000c3c3
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 11968692477
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033f3033c0ff00cc333000c0c30f0c0f30
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7c310cc733100c7031cc30f0cfc30c31
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3cdc00b3023337ccdf3c40cdc3343cd
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c3003c30f0c0f303cf08003c00c0c3
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 14528692477
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x231549fecd80155dafb36005549fecd8559a0ec9ea1566801dac82c5527fb360aad8000ea06ab60003a80002800050c0000000060000049f2180000b27c943000283b27a8
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d93e4540550008d99559a00015d000000032810000f90ca04058f6be5642c63daf9590b18c9fe5648c55dafb360058c9fe5648c6327f9592318f6be564
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761675902168) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22ab03b5f35015400765b62ab764ff358c635f662a4aab764ff352aac0ed7cd4002d7d98a901635f662a4b18bfd98a9000aff662a4058bfd98a98c62ff662a4b18d7d98a9
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aac0ec9afe2ab001d6d72a8c000100daa300004032aac0ec9afe315764fb7a2c540ed6de8055764fb4a01540000c0acd500003022c55d93edea31503b5b7a
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3080833849709) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3080833764761) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed7d27f800e83b5076527cbb278000), (unpackWindows 12 3 5 0x8aac555a31896310162ab36315162ab35402a80028000), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761675902168) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3080833849709) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3080833764761) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 15808692477
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030c3c030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf10c3c400f1c03c40cf1f00c7f30c300c7330cf0c30330c3cc303031
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccdcf334fccdf33370ccd333343ccdcc337c0cd0c337fcf1cf3c4fcf1303340ccd
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033f000ffccc2c000f003fc330bc0c20330b00c2f000800c230308ccc2
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 17088692477
noncomputable def c373tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c330303c0c30330
noncomputable def c373tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c30cf0c30030c3ccc3f3300c033030c
noncomputable def c373tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c373tlll c373tllr
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c73cf13f3c7ccf1c33c4ccf10f3c700f1cc0c400f1f00c4f30cfcc30c0310c0c40cf1
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c373tll c373tlr
noncomputable def c373trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf334cccdf33340ccdf033430cdcc3370ccd
noncomputable def c373trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c030830023f337fccd3000b3002
noncomputable def c373trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c373trll c373trlr
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfc033fc0cff003f3000c003f300ff3cc2f33083cc2c330830c2cc3080cc23330b0003
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c373t⟩
theorem c373tlll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlll.values = true := by
  decide +kernel
theorem c373tllr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tllr.values = true := by
  decide +kernel
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c373tlll c373tllr (by decide +kernel) c373tlll_closed c373tllr_closed
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trll.values = true := by
  decide +kernel
theorem c373trlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trlr.values = true := by
  decide +kernel
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c373trll c373trlr (by decide +kernel) c373trll_closed c373trlr_closed
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 18368692477
noncomputable def c374tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c374tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3330c3c33c0c003300c303030c
noncomputable def c374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c374tlll c374tllr
noncomputable def c374tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f1c0c4331ccc70f1
noncomputable def c374tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337f0d033730d3037c0d0c34f0d
noncomputable def c374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c374tlrl c374tlrr
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c374tll c374tlr
noncomputable def c374trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308302cc08002f3343cdcf37002
noncomputable def c374trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3033c0cc030f0b3c2000fc03
noncomputable def c374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c374trll c374trlr
noncomputable def c374trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcfc3330fcc30f0ffc3
noncomputable def c374trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c374trrl c374trrr
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tlll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlll.values = true := by
  decide +kernel
theorem c374tllr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tllr.values = true := by
  decide +kernel
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c374tlll c374tllr (by decide +kernel) c374tlll_closed c374tllr_closed
theorem c374tlrl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlrl.values = true := by
  decide +kernel
theorem c374tlrr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlrr.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c374tlrl c374tlrr (by decide +kernel) c374tlrl_closed c374tlrr_closed
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trll.values = true := by
  decide +kernel
theorem c374trlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trlr.values = true := by
  decide +kernel
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c374trll c374trlr (by decide +kernel) c374trll_closed c374trlr_closed
theorem c374trrl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trrl.values = true := by
  decide +kernel
theorem c374trrr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trrr.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c374trrl c374trrr (by decide +kernel) c374trrl_closed c374trrr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 22208692477
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003fc0cfcc0c23330b000303334cccd033c4ccf130334c002
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 23488692477
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c3cf080030c0c3c3
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 24768692477
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cf3c0ff0ffc0f30fcc033000c0c30ccc0cf0
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf13cc7f3103c70310cc7f0ccc30f0c00c7331
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2ff37002cc083cdcf34ccd03370cdf334fcd
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff3c300fc33f030f0c3cf080030c0c3c3
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 451908477
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c0330ff0ffc000c33c3cf000c0c3003c03f0
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc4f3103c70f1c0c43310f30fcc00c7331
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec038302cc08f023f34002c3343cdcf37002
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c30f3b3cecc380cec338003
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 455108477
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0c0c3333cf000c0c3033c0ff0
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c43f10034f31c0c4331ccc40f1
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e0c0b3023c080020f373cd3f37002
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0c003cc3b0cecf380c3
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 467908477
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03c3c0fcf0ccfc33c30000c33030030c33f30
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ccc4cf310fcc4c0313ffc0300c0f030cc31
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0233008330233c083fcd3333433cd33f34c002
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc3c0f0cc3c3c3f0cc0c3c000f0c03c3c0cccc3
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 477508477
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc03ff00cfc03cf03f3c333f00c3c33c30cfcc33030000c030300f0c0f0f0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100334cf310ccc40f310fcc4c031330c43c0c3ffc0300c000c40331
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc080f0e03c0803020cc08cf0230008cfcd0ff3433cd3333403cd03f34cc02
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc333f0cc3c300f0f03c303f0cc0c30330f0f030300f0c030030cccc3
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 487108477
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300313033c0cf333cf03fc3c3000c0c3033c3ff0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d33c7cf13fc7f3103c733130c43313cc70f1
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02c008302cc0b3cd3f37ccdc334ccd0f37fcd
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3000c0c3c30ff3ec3fb33ec0f833e3cfb3fe
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 499908477
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4333103cc43ccc0c03030cc300c433f00f3c0fcf03c3c00030cc0c030f0033c03ff0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc33330c03c3c000c0f3e33cf8c0c303c08c0020cc0833cd3033403cd03f34c03e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 509508477
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc400f100cc4300c300c433310cfc03cf03f3c030f0000c330303c3c03ff0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0cc3c000cc0c33330c330203c080fcd00f3433cd300080f3e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 448716477
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0cf3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc3130cc4cf31000c4c031cffc0300c0f0300c31
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf020000cc00233008c30233334c3cd00334c0cd03334cfcd
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0f00c3c330f03c30cc0f0f03c300c0303c0c0c3f03
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 499948477
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7fcc00c70310f333ccc330cccf330fcc
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300200fb3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 451972477
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4fccf3303cccf33fcc
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdcfc4ff1ffc70fd
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cec00800ec03b0ce
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 455172477
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fccf3303cccf33fcc
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc403d
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cefff7002c03b0ce
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 458372477
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0c33333f000c0c300fc0ff0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4031cf30fccff33031
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cec00800ec03b0ce
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 467972477
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc300c40ff00c03033cc0fcc003f0000c330300ccc033f0
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000cccce30f38cfce03ff4c00203fc4c0fd033f4c0ce
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 471172477
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4c31f0c4331ff300310f333cc3f33031
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ff103f70fd0fc73f1fcc40f1c3c4ff1
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ce0f3b3cec00b00ecff4ffdfff40ce
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 474372477
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333cc3333ff03033ccccfc3cf00fc3c3000c0c3033c0ff0
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13cc7f31c3c7c310cc7031ff3003130c7331
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0b0023ff7ffd300bcfd0ff70fdffc40fd33f73fd
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3000f003c30f0ce0f3b00e3c0bf02033b3ce
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 477572477
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0300c03fc033f0ccfc03ff0cc3c33f30003c33c30000c33030cccc33cf0
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d030f403f133cc400f103fc4c031330c433cc0c3303ccc0ff30c331
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30338ccce30c38c00e33038cf0e30c08c002330080ffd333f4c3fd33ff4cf02
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c3c3f0f00c3c3c0c3f03c330c3c03c0c0c300333f3b0003c300c3303
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 483972477
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7fcc0f333cc3f30031
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c394tll c394tlr
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 487172477
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c703130c40f13f33fccf3303cccf30031
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f40fdcfc4ff1ffc70fd
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f83fecffb03efff700200f80fe
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 490372477
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333cc3030cccf3333f03fc3c3000c0c300fc3ff0
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f130c7c31ff30031c0c40f1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02c0fbffdc008c020ff73fdc3f4cfdf3f4ffd
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 499972477
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fccf3303cccf33fcc
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fefff7002c0fb0fe
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 503172477
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7fcc0f333cc3f30031
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff4ff1f3c43f1cfc7ff1
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fefff7002c0fb0fe
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 509572477
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d00fc40ff1300c433cc0ff3000f10c3300ff00c0300cf0000c330300cfc03ccc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc30f30c33c3c000cc3fe33ff830c3303f8c33e33cf8c002303f40ffd300f8ccfe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 451980477
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 455180477
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 458380477
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3000b002c0380fdcfc4ff1ffc70fd
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 461580477
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 467980477
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf00c030f3300ccc33330cc3c03c30cf0c33030000c030303c0c0fc30
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f103fc400f1330c4c33100fc433cc3cf303ccc0c330f0cc3f330c031
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ef0038cc0230ff4c00230c08ccfd0f3f430fd003f4c0fd033f403fd
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030f0cc3c000f0c03c0c0fc0ce3333bc30ef3038c30e3033bccce
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 471180477
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330c0c3333cf000c0c30f0c3ff0
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31ff30031c0c7c31
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7ff10fc73f13fc40fd
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cecf3b002cff4ffdfff700e
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 474380477
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c3ff000c0c30f0c0c0c
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13cc7f31c0c4c31f0c40f1
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3000f003c30f0ce3c0bf02c03b3ce
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 477580477
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1300c400f100fc430cc000c330300c030f0cc
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf003f003b00030c00cc0020c0f400fd303f4c00e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 483980477
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0f80fdcfc4ff1ffc70fd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 487180477
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1c3c43f130c4031c0c40f13f30cccf333c3000c0c303033fcc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fb3fec008ffdfff703e0ff4cfdf3f40fdffc4c3dc3f73fd
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 490380477
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff300313030ccc00c0c30f0c3ccc
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3fc7ff103f43f1f0c40f1c3c73f1
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec008c02f008ffdf3f43fdcff7ffd
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000fcfef0fb0fe33fb3fe
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 493580477
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c4cccf330c0c00c0c30f030031
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300f0fdc00b03e00f703dcfc4ff1ffc40fd
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 499980477
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1c0c40f1ff33ccc3f300313030ff0ffc0cf000c0c30f3c0ccc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8003c0fbffdc00b0fecff70fd0ff7ff1cfc4ff103f4ffd
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 503180477
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f030ccc00c0c303033ccc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fdc00b03e3fc7ff1f3c43f1cfc40fd
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1728788477
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4c0c00c0c300030031
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c003033f3c2000b0020f08fc2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 3008788477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fd00c703100c0c3030300f1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf000c00f033f3c2030b0c20f08fc2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5568788477
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c403100c0c303033031
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc2c0083c2cf08003
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 11968788477
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0300ccf3c33f30cc3c333f0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfd30ff4c0fd030f400fd033f4c33133cc40c31000c4c031330c400f1
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0c3303c300c0003c000c03030cf0800c200f08c30230008cc0233c083fc2
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0033cc0cf3333f0fc30003f0cc30fc0f00c3c0f0c0c0f
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200451) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200451) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 14528788477
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303ff3c2c0083c23f080fd03c70f100c403030c0c0cc0c70fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 23488788477
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303ff3c2c0083c23f080fd03c70f100c403030c0c0cc0c70fd
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c420M : Machine 4 := unpackMachine4 24768788477
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd003c4033103cc40f3d0c03033f00ffc030f0000c330300f3c0c031
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffcc0ff03f0c0f3f333ff00030330c33c2300080cc203f0833c3
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 448796477
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4300c300c403310f3c033f0000c330300c3c03ff0
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3c000c0cc30cf0c0ffd03cf4c0fd00ff4c002
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 3136692477
noncomputable def c422tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c03030cc0c30330
noncomputable def c422tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc33c30c0cc33030cfccc0300c00c30c30c
noncomputable def c422tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c422tlll c422tllr
noncomputable def c422tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f1c03c4c031fcc300031c00c7c031
noncomputable def c422tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0337fcf1003373cf1333c7ccf10f3c4fcf1
noncomputable def c422tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c422tlrl c422tlrr
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c422tll c422tlr
noncomputable def c422trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3343ccdcf334cccdf03340ccdc3337cccd
noncomputable def c422trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333080cc2c3308c0c23000800c2c030bc0c2
noncomputable def c422trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c422trll c422trlr
noncomputable def c422trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf003fc00c3003c000cc003f000f3003
noncomputable def c422trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c3ff00f00c3f300f3003fc00f0c03cf00f
noncomputable def c422trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c422trrl c422trrr
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c422t⟩
theorem c422tlll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlll.values = true := by
  decide +kernel
theorem c422tllr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tllr.values = true := by
  decide +kernel
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c422tlll c422tllr (by decide +kernel) c422tlll_closed c422tllr_closed
theorem c422tlrl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlrl.values = true := by
  decide +kernel
theorem c422tlrr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlrr.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c422tlrl c422tlrr (by decide +kernel) c422tlrl_closed c422tlrr_closed
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trll.values = true := by
  decide +kernel
theorem c422trlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trlr.values = true := by
  decide +kernel
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c422trll c422trlr (by decide +kernel) c422trll_closed c422trlr_closed
theorem c422trrl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trrl.values = true := by
  decide +kernel
theorem c422trrr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trrr.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c422trrl c422trrr (by decide +kernel) c422trrl_closed c422trrr_closed
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 3136708477
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3023300803020333400f100334c002000c4300c0f0303c30000c030300ccc00c31
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0330f0cc30030f030330c0f00c30f00f0c033300c3003c000cc0030300c0303
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 3136716477
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33008c3020333400f100334c002000c4300c0f0303c30000c030300ccc00c31
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc30003cc30300c0f0303c030f0c033300c3003c000cc0030300c3c03
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 3136788477
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030803d03f70fd00c40f100c0c3030330f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf000f0030f0b3c23f08c03
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 3136796477
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33008cf02033f400f1003f4c002000c4300c0f0303c30000c030300fcc00c31
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c30003ccf0303c0f0f0300f0f0c033300c3003c000cc0030300c3c03
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 8256644477
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0030c00cc002000c0300c003c70003
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 9536692477
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f0ccc30f0c00c7c31
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2c008302cc08ccdf3340cd3037c0dc334002
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f0c3c00fc03cc0f0c0f303c00cc03f00c0c3
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 9536708477
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3020000ccc0200334c00200c083c0c000c43c30000c030300c03000f1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030c000fc0c0cc3030030ccc030f00c0c033000c3003c300c0303
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 9536788477
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1003f4003100cc40f310cfc03ff0000c030300c3c0300c
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c30030003c00cf03f0b000303ff4c00200f08c003
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 10816644477
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f000f003300c002c0080f100c0c0cc3c4c02
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14656692477
noncomputable def c432tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x551a0003680002a37c50c000b8df1430002800050c00000000601546800018000018df0600002837c50c
noncomputable def c432tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bd48df2f41ef5037cbd001548df2f40055037cbd0015401f2f40af5007cbd07bd401f2f40af5037cbd0
noncomputable def c432tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2551287232) c432tlll c432tllr
noncomputable def c432tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bde8df1571ef7837c55c015e8df1570057837c55c015e01f1570af7807c55c7bde01f1570af7837c55c
noncomputable def c432tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15e3e5dea40006f83281000a3e5dea55468008de0015f8df1570af7e37c55c7bdf8df15700000003281
noncomputable def c432tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128059286876) c432tlrl c432tlrr
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127388199888) c432tll c432tlr
noncomputable def c432trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa8006f8d4aaa0003e357aa8000f8d4af7ef977a97bde3e5dea4002ef977a9015fbe5dea5ef7ef977a9
noncomputable def c432trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bd4006e9c9ef50003a720154006e9c805500003022aa8046f8d5eaa011be3500008c6f934af50003a72
noncomputable def c432trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107218443829) c432trll c432trlr
noncomputable def c432trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aa80001a3def5231ba722a8c000100c055231ba720154046e9c8af5011ba727bd4046e9c8af5231ba72
noncomputable def c432trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aa80461bbdeaa00086ef2aa80461bbdeaa00006ef0154002306c002811882b2aa80001bbcaaa00086ef
noncomputable def c432trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36768151) c432trrl c432trrr
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127351102066) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753648891817) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18df11be037c00f88c6c08d801b023000200018000), (unpackWindows 10 3 5 0x1eaa15547bde57bc057bdea2bd402a80028000), c432t⟩
theorem c432tlll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlll.values = true := by
  decide +kernel
theorem c432tllr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tllr.values = true := by
  decide +kernel
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2551287232) c432tlll c432tllr (by decide +kernel) c432tlll_closed c432tllr_closed
theorem c432tlrl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlrl.values = true := by
  decide +kernel
theorem c432tlrr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlrr.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128059286876) c432tlrl c432tlrr (by decide +kernel) c432tlrl_closed c432tlrr_closed
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127388199888) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trll.values = true := by
  decide +kernel
theorem c432trlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trlr.values = true := by
  decide +kernel
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107218443829) c432trll c432trlr (by decide +kernel) c432trll_closed c432trlr_closed
theorem c432trrl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trrl.values = true := by
  decide +kernel
theorem c432trrr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trrr.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36768151) c432trrl c432trrr (by decide +kernel) c432trrl_closed c432trrr_closed
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127351102066) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753648891817) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14656708477
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c08000330008cc0200c083c0c003c43c30000c030300c03000cd
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030c003fc0c0cc3030030ccc030f00c0c033000c3003c300c0303
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14656788477
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdc0080f100c0c3030330f1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc033f08003c00c03f
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14656796477
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000330008cc0233c083c0c003c43c30000c030300c03000fd
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3000ff0f0333c0c03c33300c3c030c00c0c03c300c0f03
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15936692477
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fc003c0080c2c00f0f130c40f10c30030f0c0c0ccc30ccd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15936716477
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c4cf1f3c4c31f0c4c0c00c3c30f0300f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fcc03000f003f00cc3f
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 15936796477
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ff300c003c00c03f33f40f1c3c4c0c00c3c3030c7002
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 21066244477
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55220cc3e015509330f8aac0110a320000c78ca0405500003022ab1684a8c8002c18f50c000b263d430000498f18000000000600000418f180000a00014300000003281
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1548b4258c05542d096356290b42d2caac01168532ab1685a14c002da1262b56280022d0c055000881b00008831e5c000424c797000a04418ad58a22d0b4b
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949747715) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb42c045ad0942d045a004424c7c18f849888300040000), (unpackWindows 4 3 5 0x2ab002a80028000), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949747715) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 21069444477
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f3003b00033000c00f100fc4300c000c000f00c330c002
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 21082244477
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003000ff00030c008c00e3000c00f100fc4300c000c000f00c330c002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 21085444477
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f3003b00033000c00f100fc4300c000c000f00c330c002
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 21111044477
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000800f10c3c403f13c03000cc000c000f00c03030cc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f0c00cf003000fcc003000f8c03ec000fc003
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 21117444477
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0020f33000f100fc4300c000c000f0033c030cc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cc3000fc300330cfb00033000c30c3
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 22336644477
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0030c00cc002000c0300c003c70003
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 23616644477
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0033308003300f00203080f100c0c0cc3c70c2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 755868477
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7cccffc0c0c3330fcc
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecff80fec00803ec0fb0fe
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1984692477
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c003cc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 3264692477
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 4544692477
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1c03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000ff0308c002303080033c0337fcf1003373cf1f33c43cf13f3c40002
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 5824692477
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000ff0308c00230308003300334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 8384692477
noncomputable def c452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0cc0c330f0cc03030000c0c030f00c00330
noncomputable def c452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c400f1c03c4f30cfc030330cccc33f30c
noncomputable def c452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c452tll c452tlr
noncomputable def c452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1f33c43cf1cf3c70cf13c3c7f0f1033c4ccf1
noncomputable def c452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003fc0c2c00cfc0020033700cd30008c0c2
noncomputable def c452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c452trl c452trr
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c452t⟩
theorem c452tll_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tll.values = true := by
  decide +kernel
theorem c452tlr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tlr.values = true := by
  decide +kernel
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c452tll c452tlr (by decide +kernel) c452tll_closed c452tlr_closed
theorem c452trl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452trl.values = true := by
  decide +kernel
theorem c452trr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452trr.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c452trl c452trr (by decide +kernel) c452trl_closed c452trr_closed
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 9664692477
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c33030c30c30300c3ccc3f33000c30333030cc3c33000cc000300c0c33030c0cc33330
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1c03c40cf1f30c70c31330c400f1f00c70031300c7f30cccc30f30c000c40c31
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccdf33343ccdc3337c0cd03334cccdc0337fcf1003373cf1f33c43cf13f3c4c0cd
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030fc003c030fc00ccccc2f3308000f03308c0c2f030800c2ff334c002c030b0cc2
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 10944692477
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000f30308c002f000bc0c200334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 12224692477
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4f30c0cc33330cfcc330cf1
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c2c0308c0c230008fccdff33400c20f334cccdf33340ccd30337c0cdc33373ccd
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030fc003c030ff30cf0c33330cc000ff00cf0033300cfccc2c3308ccc2000cc0c33
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14784692477
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 16064692477
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30cc3c3300c0300330000c030303c0c30330
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fcc303031003c7330c30c33c30c0cc30f30c
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3f3c7fcf1003343cf1c33c4ccf1f33c73cf1
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003ff030b0033000ff00c2cc334c00200308c0c2
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 17344692477
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c33030c30c30300c3ccc3f33000c30333030cc3c33000cc000300c0c33030c0cc33330
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdff3c400cdcf3c7ccf10f3c4fcf1c33c700f1033c7f30cccc30f30c003c4ccf1
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030b00c23030b300230008300200308fccd0f3373ccd33337c0cd033370ccdf3337fccd
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f00cff033fc00fcc033000fcc03fcf30bccc20f30b0cc2cc3080cc23330b0033
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18624692477
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30cc3c3300c0300330000c030303c0c30330
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1fcc3000f1c03c7330c30c33c30c0cc30f30c
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdff3c400cdc03373cf1333c7ccf10f3c4fcf1
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003fc00cc3033000fcc0c23000800c2c030bc0c2
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 22464692477
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f1003c700f13cc30330cccc33f30c0c030c330f0cc00330000c03030c0cc3300c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ff030b00333000800cdc0334c0c23f3c43cf1cf3c4ccf1033c70cf1f33c7fcf1
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23744692477
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 25024692477
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c700f13cc30330cccc33f30c0c030c330f0cc00330000c03030c0cc3300c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f303cfc0f3f0308c0023030b003300334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 704708477
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08033c3370f10334c0c00c0c3003c7002
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 10944716477
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd0c03000f1c03c700cd
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cf0c0233008c002c3f34cfcd0ff340c02
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3c3f3303c3f0f33c0cccc33303ccccf33
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 23744716477
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd0c03000f1c03c700cd
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cf0cc233308c002c3f34cfcd0ff340cc2
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cfc3f3303cff0f33c0cccc33303ccccf33
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 755948477
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc03c70f10f333ccc330cccf330fcc
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7002c3f43fd3fc7ff103f73fd
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 707972477
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fccf3303cccf33fcc
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cecf380cec00800ec03b0ce
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 711172477
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cecf380cefff7002c03b0ce
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 714372477
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7fcc0f333cc3f300f1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c469tll c469tlr
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cecf380ce003b00ec3380023ff7ffd0ff7ff103f70fdcff7002
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 727172477
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc73313f33fccf3303cccf30c31
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ce0f3b3cec00b00ecff4ffdfff40ce
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 730372477
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f13f33fcc03c73f1
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c02cff4ffdfff7c02
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3cf38033033b0ce0f3b033
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 733572477
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13f33fccf3303cccf300f1
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf3300ccc33c3383cecf3bc33
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 739972477
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ffb3fe03fb002c0fb0fe3ff43fdcff40fd3fc7ff1c3f7ffd
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 743172477
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4fccf3303cccf33fcc
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff130f70fd
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f83fecffb03efff700200f80fe
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 746372477
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13f33fcc03c43f1
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc02c0f8c3efff70020ff73fd3ff4c02
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 755972477
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c476tll c476tlr
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 759172477
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff030333f000c0c300fc0ff0
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4fccf3303cccf33fcc
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecff80fefff7002c0fb0fe
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 765572477
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7fcc0f333cc3f300f1
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfefff7002c0fb3fd03f70fd0ff4ffd
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf30ffb3fe00cfcf3
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 707980477
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 711180477
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0380fdcfc4ff1ffc70fd
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 714380477
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c03b0fd3fc7ff103f4002
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 717580477
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c483M : Machine 4 := unpackMachine4 723980477
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac7ce930aac800c7d0000b663e930058d98fa4c000afb3e930058818fa4c000ac63e930002800050c000000006014648000180000a063e930058b18fa4c
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x167cca040003e732812ab2000e9b000000032810000c7cca04058d98c7d0000afb31f40058b18c7d001620631f40002b18c7d0000b6631f40002b1f67d0
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672712656) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16800318f8b1a000c63e0154063e794055000030256680001838aa30003da5000ac7ce2a400031f39950001663e6540003ecf995015401ef264002b18f9c5
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x169663ed38aa300004830168c7d98f805a018fb4e0168c63ed38b1a598c63e0168fb318f8b1a318c63e2c6806318f805a318c63e016966318f8b1a3ecc63e
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24160814654) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51968405) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x31f663e6fb3ecc7b18f031efb32cc6318c031800300018000), (unpackWindows 6 3 5 0xaac80b1015455180028000), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672712656) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24160814654) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51968405) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 727180477
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7f3103c7c31ff30c313cc7ccc3030cccf3c003030c3c30ffc0fcc
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0cecf3b0023ff7ffdc0383fd33f7cfd03f73f13fc7ff1c3f73fd
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 730380477
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c0c303033ccc
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f00b00e00cf002ffc40fdc3f4c02
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 733580477
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1ff300f10fc7ccc3030cccf3c003030c3c30ffc0fcc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfc333ccc033c33b3ce30cf0023ff7ffd0ff70fd33f7cfdcff700e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 739980477
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c0f80fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 743180477
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c4c3103c43f13f30cccf333c3000c0c303033fcc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c0fbffdc00b0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 746380477
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c0c303033ccc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf03e00cf002ffc40fdc3f4c02
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 755980477
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1ff33ccc3f300f13030ff0ffc0cf000c0c30f3c0ccc
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe00cf03efff7002c3f83fdcff40fd3fc7ff1c3f4ffd
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 759180477
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3300f1c3c7c0c00c0c303030ccc
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c0fbff10fc73f13fc40fd
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 765580477
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c7c0c00c0c303030ccc
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0f803333cf0fd3fc7ff103f7002
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1984788477
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c033033f3c2c0083c23f0b0fdc3c40fd303003030c000c03c4002
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 3264788477
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033f3c2030b0c20f08fc2
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 5824788477
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf08033c3f70f103f4c0c00c0c3003c7002
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 8384788477
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c430f1cc3c4f0f1fcc3000f10cc33330c3cc3300f1
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000bfcf1003f700fd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033f0033c003c00cfc0f08c3c23030bc0c200f0bc3c2
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 10944788477
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f70fdc0080f100c0c3030330f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033cfc23c083c2cf08033
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 14784788477
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08033c3f70f103f4c0c00c0c3003c7002
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 23744788477
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08033c3f70f103f4c0c00c0c3003c7002
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 707996477
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033c00b00e0fcc0fd03c70f1333003030c0c0cf3330fd
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 711196477
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c3f7002c0383f3
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 714396477
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033000b002c0383f3
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 717596477
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033c00b00e0fcc0fd03c70f1333003030c0c0cf3330fd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 730396477
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033300bc02c03b033
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 739996477
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033c00b03e0fcc0fd03c70f1333003030c0c0cf3330fd
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 746396477
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300b03e00cc3f3
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 759196477
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3300f1c3c7c0c00c0c303030ccc
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf03e03f70fdc008033
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 765596477
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c7c0c00c0c303030ccc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c00b03e00cfcf3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 819868477
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c4c3103c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc0c0c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fec00b03ec3f8fcd0f373cd33373f13fc7ff1f337fcd
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 2048692477
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003f002c3c4ccd030b30c30c4c0c00c3c300c300f1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 3328692477
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c33c3300c030030c00cc30330000c030303c0c0c330
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c43031003c4f30cf0c30330cccc33f30c
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3f3c7fcf1003343cf1c33c4ccf1f33c73cf1
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ff030b00330003f00c2cc334c00200308c0c2
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 4608692477
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00fc008ccd00080c203c730c30c4c0c00c3c300c330f1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 5888692477
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003f002c3c4ccd030b30c30c4c0c00c3c300c300f1
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 8448692477
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c3c33f0c3033c0c00c3030f0c030c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2c3080333337ccdc3c4cf1f3c7002
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 9728692477
noncomputable def c515tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc0f030000c03030cc0c00330
noncomputable def c515tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c30300ccccc0f330fccc0030c
noncomputable def c515tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c515tlll c515tllr
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c700f1033c7cc31c30c4cc31003c43031300c7c031000c7330c3cc33f30cc00c40c31
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf334cccdf33340ccd0c33730cdc3334c0cd0033700cd3f3c7ccf10f3c73cf1ff3c7c0cd
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c3f000f00c3f00333330bccc20003c0cc23030bc0c200308fccdff334c002c030b0cc2
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c515t⟩
theorem c515tlll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlll.values = true := by
  decide +kernel
theorem c515tllr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tllr.values = true := by
  decide +kernel
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c515tlll c515tllr (by decide +kernel) c515tlll_closed c515tllr_closed
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 11008692477
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00fc008ccd00080c203c730c30c4c0c00c3c300c330f1
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 12288692477
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00f0308ccdc00803303c730c30c4c0c00c3c300c330f1
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 14848692477
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30cc3c3300c0300330000c030303c0c30330
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fcc303031003c7330c30c33c30c0cc30f30c
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3f3c7fcf1003343cf1c33c4ccf1f33c73cf1
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003ff030b0033000ff00c2cc334c00200308c0c2
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 16128692477
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300ff002c3c4ccd030b30c30c4c0c00c3c300c300f1
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 17408692477
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cf0333008ccdc0080c203c730c30c4c0c00c3c300c330f1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 18688692477
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313c33f0c30c430c00c3c30303330c
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30803330cf002c3c4ccdf3340c2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 22528692477
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300ff002c3c4ccd030b30c30c4c0c00c3c300c300f1
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 23808692477
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f0308ccdc00b0c203c730c30c4c0c00c3c300c330f1
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 25088692477
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c3330c30c700c00c3c300030c0c
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00cc0f3c3cf0023034ccd00080c2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 771908477
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc30ecc3b002cfc4ccdc03b0f130c40f13030030f0c00f033303f1
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 775108477
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e00ccccdc00830e30c40f100c3c3030330f1
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 781508477
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cc38033c03b002003830e30340f1c3c4c0c00c3c3030c4ccd
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 787908477
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaf78e185542bde0661551ef78198554015e3861550002800050c00000000600c928000180b4ca00006000550e18a98
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55a6000183556980002810000000ca05ef50e18ad82bd40662b61ef50198ad82bd43862b614648000281
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036857172) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000302015f0c55ea4af7c3157a97bdf0c55ea5ef7b3157a955a6000e054057b3157a92bdecc55ea4002c3157a9
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aac000e70caa300004837aac00026ccaf50070b627aac0033139eab0070c4e7bd40032d89ef50070b62
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730950208550) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1401367312405) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x70c019800e000300018000), (unpackWindows 12 3 5 0x7aacab4def795ef015ef7a8af500aa519255180028000), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036857172) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730950208550) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1401367312405) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 791108477
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aae01c33a14648000281016e38333a000be60cce8016f98333a000bb18cce8002f06333a0002800050c00000000600c928000180000accc332000b8e0cce8
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154386617406ab18c6650000c666174000419985d000b0666174000419ab990154386ae64000661981500019848a0546480038150000c66ae64002c19abb9
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8c01c3498002c33072a0000ccc0c0800043303020000ccc245806ab3306652baaccc199406a807066501aa383199406ae60c6652baa01c19940550000302
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd9866b0c0576619ac3000d0666b0c0030e19ac3015c3866b0c057660cd562a8c000120c0570e0cd56000d06335580030e0cd56000d98335580033199ac3
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 857263446) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28657108581) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcc3238660ccb199666001c33060e0c8318c6300018000), (unpackWindows 7 3 5 0x2b805528c92a8c00180028000), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 857263446) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28657108581) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 794308477
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000b00f10c3c430cd3c0303031000c0f0300c03000f1
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333c0c3b003300ccfcc020300b0c0233008030e
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 803908477
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd03370f130370cd30c4ff03033c3000c0c3033c00f1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf33e00cf0f3c0f8f0200f83023f37002cc0833e
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 807108477
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c0c00c3c303030c31
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcf833e3337ccdc00b33e
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 813508477
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030300f1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc033f0cccf3ccf8f3e30fbc3e0cfbf3e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 819908477
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c0c3333cf0333c03cf03f3c0f0f0033c030f0000c0f030cc3c30cf0
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f10c334c3f100fc703f10cfc43031003c73ccc3c3303ccc3f33300f1
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f02cfc0b0f02300080f0233c08c3cd0cf3403cd0f3373ccdc0f3733cd
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcf003333cfbcf3e00fcfc33e03cfb033ef00f8033e30cfb0f3e
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 3328716477
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cccdc00803330c40f100c3c3030330f1
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 4608716477
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f00cf002030800f33340f1c3c4c0c00c3c3030c4002
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 5888716477
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f03cf00200cc00f30340f1c3c4c0c00c3c3030c4ccd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 8448716477
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaf78e165542bde0659551ef78196554015e3859550002800050c00000000600c928000180c4ca00006000550e16a98
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5626000183558980002810000000ca05ef50e16ae02bd4065ab81ef50196ae02bd4385ab814648000281
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036848980) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000302015f0b55ea4af7c2d57a97bdf0b55ea5ef7b2d57a95626000e054057b2d57a92bdecb55ea4002c2d57a9
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7ab001c2d3deac00039c37ab00032d3caa30070b272bd401c3169ef50070c5a2a8c000120deac00009b3
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127351041114) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1401367312405) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x70b019600e000300018000), (unpackWindows 12 3 5 0x7ab0ac4def795ef015ef7a8af500aa519255180028000), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036848980) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127351041114) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1401367312405) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 9728716477
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2be601c15b26ab8070de09be600015b26ab8000db000000000600c928000180000a0001430aab8070de0
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cde386e705f37801b9c1015e386e7040550e18b9951920000a0400000032815192000e055f350e18b99
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678315222380) c539tll c539tlr
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9be70dc1eac002c3707ab2be70dc1eacaf983707ab2a8c01c309e6a30070c279be60dc1eae6a300004837cd4000e908aa3000048301540000c09f35001b85d0154386e175f350e1b85d7cd40000c0a6aa000060f
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2144530910161) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe1b003601c00018000), (unpackWindows 11 3 5 0x137ccaf9be6f015ef9a805528c99a8c55180028000), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678315222380) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2144530910161) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 11008716477
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000b00f10c3c430cd3c0303031000c0f0300c03000f1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f00ccf033300c3fcc020300b0c023300b0033
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 12288716477
noncomputable def c541tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xadde6739b80276ecce6e0addce739b82b7639ce6e009dce739b8027799ce6e009d80739b82b7601ce6e0002800050c00000000600c9280001805576000e6e009d8e739b8
noncomputable def c541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a39bb764004ce6edd90013375b704aaa806edd9001239bb76546480002810000000ca0409dce6ecd8027737666e009d8e6ecd8027799bb3614648003715
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746715298232) c541tll c541tlr
noncomputable def c541trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4cdd976d01540000c08056e67376d015b39cddb4004e67376d0012eccddb40048e7376d015a39cddb4004bb2edd9001399bb764056e66edd92aaa01cddb4004ce7376d
noncomputable def c541trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb39bacdc0550e6eb57000199bac9c0003b2eb27000b3759aac0550dd6a9b2a8c01bac9c00065d64830000eb4120c0004dd64830001375a05c0004e6eb27
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949747843) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23301909977) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26eccdd6766799ce7398e7300e6ecbb3374e6e1cdc01b80018000), (unpackWindows 8 3 5 0x2aaa02b405528c9001255180028000), c541t⟩
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tll.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlr.values = true := by
  decide +kernel
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746715298232) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trl.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trr.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949747843) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23301909977) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 16128716477
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c0c00c3c303030c31
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfc0333337ccdc00833f
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 17408716477
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f00ccc02330b03333340f1c3c4c0c00c3c3030c7002
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 18688716477
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030300f1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3f00cfc3333cfc3f
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 22528716477
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c40cf1c33c4c0f1003c700f1f03c7f30cccc30f30ccc03000303c0c0300c0cc303031
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33fc0cfcc33fc00ffc0c2c00cc033f3000830cdcc334fcf10f3c73cf1ff3c4c0c2
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 23808716477
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033f333080cc2c330b00330c33400f1c03c4300c000c0f0300c0c4c002
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 25088716477
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4d6d6b5500136b5ad54004dab6b552aa601bad540568dd6b550012eb5ad5400000032815192000dc54002800050c00000000600c92800018051920000a04004dad5b45
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bad6ab70154375ab3c0005ad6aa700016adaa9c00056d6aa7000aeb55aac0005ad58970154375666c00056d54832a8c000120c0005ab148300016b5520caa3006eaa7
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad6adaceb5ad5b0dd6b5aa01b80018000), (unpackWindows 5 3 5 0xaa519255180028000), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 819948477
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc7fcc0f333cc3f30c31
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0083fdffc4cfdf3f73fd
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 25088756477
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc008cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 771972477
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338033000b0f133f700230c43cccf3000c00c3c3030300f1
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 775172477
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff003c30f000c0c30f0c03f0
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c4c3103c4fccf3303cccf33fcc
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f403dcfc4ff1ffc40fd
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3383cecf3b00e3ff7ffdc0080ce
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 778372477
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338033c008cfd000800e03c73cc30c4c0c00c3c300f330f1
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 791172477
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc7fcc0f333cc3f30c31
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc4cfdf3f73f103c70f10fc4ff1
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3383cecf3b00e3ff7ffdc0080ce
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 794372477
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73cc30c40f103330cc00c3c3030303cc
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300380ce00cc30233f4002c00b302
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 797572477
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4fccff30c31f0303cc00c3c3030333cc
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccc0330ccf333c0080cef3c4cfdf3f70ce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 803972477
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8033c3c4cfdc00b3cc30c4c0c00c3c300f300f1
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 807172477
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc03e03f8cfdc3c4c3dc008c310f333cc0330030f0c0c0cc3300f1
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 810372477
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fcc30c43cc00c3c3030333cc
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00cfc0233f7cfdc008c3e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 819972477
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fcc30c73cc3333ccc0f30fcc
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff7ff10fc73f13fc4cfd
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecff80fefff7002c0fb0fe
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 823172477
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c7fcccf30fcc30c4cccf330c0c00c3c30f0303cc
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8033c00b03e03fbff133f73f1f3c43f13fc7cfd
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 829572477
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303f8cfdc00803303c73cc30c4c0c00c3c300f330f1
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 771980477
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f1ff30c31c3c43cc3333ccc3030030f0c000c0330fcc
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f3b3ce033800ec03b0ce0008ffdfff43fd33f7cfdcff7002
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 775180477
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c403130c70f13f30cccf333c3000c0c303033fcc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38033c03bffdc00b0cecff7cfd0ff70fd00f40fd33f4ffd
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 778380477
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38033c33b00e03383cec00bffd000b3fdf3f43fd3ff400e
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 787980477
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b1f3a4c000ac631f400588ecfa4c000afb3e930058becfa4c000ac63e930002d98fa4c00000000600c928000180000a00014300028ecfa4c
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31f3281000167cca04aac8073a6c51920000a0400000032810162fb31f40aac80767d0000a3b31f400588ecc7d0000afb31f40002b1f67d0
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764987344) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550ecf9e501540000c08aa30073da5000b67ce2a4002d98f9c50000fb3e65400031f39955192000e654000318f9950001663e6540550e7bc99
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a598fb4e2a8c000120cb1a31f663e5668000ed3805a318fb4e016801d98f8b1a007663e016966318f805a0ecc63e0168fb318f805a31f663e
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24211146302) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65483393) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x18fb007663e601cdf678ecfb31ec63df660eccb318c6300018000), (unpackWindows 7 3 5 0x556405880aa519255180028000), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764987344) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24211146302) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65483393) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 791180477
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1f0c7fcc30c4f31f330c0c3333cf000c3c30ffc0fcc
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38033c03bffdc00b0cecff7cfd0ff7ff1cfc4ff133f4ffd
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 794380477
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fccff30ccc00c3c303033ccc
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f4ff1c3c43f1cfc7ff1
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0023008ffdf3f43fdcff7ffd
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf033c3cf3cefc0b00ec338033
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 797580477
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc70f1f0c40f1f3c7fccf330fccf030030f0c0c0c3330c31
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f0ccf3300cf0cecf38c33c008ffdfff43fd33f7cfdcff700e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 803980477
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c4c3103c43f13f30cccf333c3000c0c303033fcc
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe00cf03efff7002c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 807180477
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe00cf03efff7002c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 810380477
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fccff30ccc00c3c303033ccc
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4ff1c3c43f1cfc7ff1
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c571tll c571tlr
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfffe00cf3fe33fbcfe3ffbc3ec0f8c3e3008ffdfff7002f00b0fe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 819980477
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1ff33ccc3f30c313030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c0fbffdc00b0fecff7cfd0ff7ff1cfc4ff133f4ffd
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 823180477
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1c3c4c3103c4cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe00cf03efff7002c3f83fdcff4cfd3fc7ff1f3f4ffd
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 829580477
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe00cfcf3c0fbffdc00b3fdf3f43fd3ff70fe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c575M : Machine 4 := unpackMachine4 771988477
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce00cc00e33f70020f38c3103c4c0c00c3c3003330f1
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 778388477
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38033033b00200383ce33f40f1c3c4c0c00c3c3030c4002
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 794388477
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c08c3d33f4ffd30c40f100c3c3030330f1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30f3b3ce3c080cec338033
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 807188477
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe00cccfdc0083fe30c40f100c3c3030330f1
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 810388477
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cfdf3f4c3100c3c3030300f1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fef0f8cfef3fb3fe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 823188477
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccfc33033ccccf33f00c000c0f0300c030f0cc
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4f0f10c0c400f1c03c7f0f1
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3ffc7fff10c3f43ff1c3fc4cff1f3fc73ff1
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033c0ff8c3fef0ffbc0fef000bc03e303f803fe
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 5888796477
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fc008033033c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 8448796477
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x578e365542bde38d9551ef7800c5542bde01c9551ef78072554000a00014300550e36a9800000000600c928000180c24a0000600af7800c554
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5192000e255464800028156120000a0400000032817bd401cab80af50e36ae02bd40032b81ef5000cae02bd401cab81ef50e36ae0
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036980052) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bdf1b55ea4002c6d57a9015f1b55ea4af7c6d57a9015e3955ea4af78e557a9015e0655ea4af781957a97bde0655ea5ef78e557a9
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ab0000e51deac000060f2a8c01c6c9deac0071b277bd401c7168aa300004837bd400030c9ef50003c4a2bd401c7169eac0000483
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478676723861) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71b007200e200300018000), (unpackWindows 12 3 5 0x7ab0f7bcaf780af7bd457a80552b09519255180028000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036980052) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478676723861) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 11008796477
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c08c3d33f4ffd30c40f100c3c3030330f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc3cc3f33c0803303cf3f3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 18688796477
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff00cfc33f0ffcff
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 23808796477
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc033cf08fc203ff002c3c4cfd30c4030f0c0c0c03c43c2
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1027844477
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c00b00e3fc43f1cfc7ff103c4cccf3330f000c00f030330f1
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1031052477
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330031c3c000c00c0c3003c0c0c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b00effc40cd0fc73f13fc70cd
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1031060477
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c337002c03800dcfc4ff1ffc40cd
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1031068477
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00800ec0380cdcfc4ff1ffc70cd
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1031100477
noncomputable def c590tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c0ccf0f33c0f0f00c3c330f0fc3c0c0f00fcc33f300f0c000300c0c33030cf0c3c0f0
noncomputable def c590tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3303c0c0c333fff0cffc0fff00c033cff0fcfc0cff0ccfc0fcf0ff3c033f03cfc03ff0
noncomputable def c590tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c590tlll c590tllr
noncomputable def c590tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c40c31c30c4c031000c70031f00c4ffccfcf303fcc0cf303ccc3f333fccc3cf33ffcc
noncomputable def c590tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c7ff31003c43f3133cc7cf313fcc40f313ccc7f331f0cc40331c0cc4c3310ccc70f31
noncomputable def c590tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c590tlrl c590tlrr
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c590tll c590tlr
noncomputable def c590trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0370c0d0f037f00d0c034f00d03034000d3ffc7fff1c3fc433f13cfc7f3f10ffc7000d
noncomputable def c590trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3403cdc0f34cccd033370ccdf3334c0cd0033700cd3fc340f0dc3c343f0dffc37c0cd
noncomputable def c590trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c590trll c590trlr
noncomputable def c590trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33038c00ef0038cc02fff34c00233c083fcd33f37cfcd03f3433cd3cf37f3cdc3f34ffcd
noncomputable def c590trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c3ccf03f3c00cccfcef3f3b0c3330f38cccef3338c0ce33c3bcf0ef033bc3ce
noncomputable def c590trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c590trrl c590trrr
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 7 3 2 0x3f3c3f0cc00), c590t⟩
theorem c590tlll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlll.values = true := by
  decide +kernel
theorem c590tllr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tllr.values = true := by
  decide +kernel
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c590tlll c590tllr (by decide +kernel) c590tlll_closed c590tllr_closed
theorem c590tlrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrl.values = true := by
  decide +kernel
theorem c590tlrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrr.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c590tlrl c590tlrr (by decide +kernel) c590tlrl_closed c590tlrr_closed
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trll.values = true := by
  decide +kernel
theorem c590trlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trlr.values = true := by
  decide +kernel
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c590trll c590trlr (by decide +kernel) c590trll_closed c590trlr_closed
theorem c590trrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrl.values = true := by
  decide +kernel
theorem c590trrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrr.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c590trrl c590trrr (by decide +kernel) c590trrl_closed c590trrr_closed
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1031108477
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cc3c03f000c0c3003c33f0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ff1ffc400dc3c43f1ff3003103c73f1
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02c038302cc08f02ff340020f373cd3f37002
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3c33b3cecc38f0efc38033
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1031132477
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c03bff10fc73f13fc40fd
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1031140477
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1f330031f0c70f03033c3000c0c3003c0ccc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03803333f7cfdc00bc3d03f7ff1cfc4ff130f70fd
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1031148477
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc00c7031c3c0c0c00c0c3003c0ccc
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002c038c0effc40fd0fc73f13fc70fd
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1031172477
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cecf380cefff7002c03b0ce
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1031180477
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c03bff10fc73f13fc40fd
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 1034244477
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c03bff1cfc4ff1000b0f1f3300f1303003003c30f033303f1
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1037444477
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c00b00e3fc43f1cfc7ff103c4cccf3330f000c00f030330f1
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 1043852477
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13030cccf3330f00033c3000c0c3003c300c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cfccd000b00203370cdcfc4ff1ffc4ccd
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 1043860477
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f33003103c70f03033c3000c0c3003c0ccc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00ccccdf337002c0340cd3fc7ff100370cd
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1043868477
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c7cccf030ccc03c40f0c3c0c3000c3030f0c0c0c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033f33700200380cdc334ff10fc73f1ffc4ccd
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 1043900477
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f00cfc0ccf0303c030f00f3c0f3300fcc0fc30000c0f0300ccc0ff30
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c433f1030c4033103cc4fccc3cf303c0c0ffc0300c3c330ffcc
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc0ef0c38cf0233008c302f003803cd03f340ccd00c3430cd0f334c002
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fcf0ff3c3ccf00f3c33cf0033c30cfc3cef033bcccef3f3b0333
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 1043908477
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc400f10cfc4fccc0f030f0cc3cf30c3f0303c0ccf03f0c000303c0c00c303ccc0300c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3c0ccf00f3c00cfc0cef333b0c3300c3bc00ef3038cc020f334c00230c0bc30e
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 1043932477
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7c0c3333ccc03c30f000c0c30f0c0c0c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b00e03f70fdcfc4ff1ffc4cfd
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1043940477
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f333c3103c70f03033c3000c0c3003c0ccc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cccfdf3f7002f0f40fd3fc7ff130f70fd
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 1043948477
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4ccc3033c0cf3330f00033c3000c0c3003c300c
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e00cf00e000b002303b0fd33f7ff1cfc4ff103f7cfd
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1043980477
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00c030f330303c0ccf00f0c0fc30000c030303c0c03330
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc400f100fc433f13f33033cc0c330f0cc0f330f3cc
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ef3038c3023003bc00e00ff4c0020c3f40cfd0f3f4cc02
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf0c33c0ccf00f33333bcccef0c38c0cef033b0033
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1047052477
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4cccf330c31c3c300c00c3c3003c0c0c
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b00effc4ccd0fc73f13fc7ccd
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1047060477
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4c31f330031f0c70f03033c3000c0c3003c0ccc
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380333337ccdc00b00d0337ff1cfc4ff100370cd
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1047068477
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c03bff10fc73f13fc4ccd
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1047100477
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0c3f00cfc03cf0fc3c0ccf0ff3c0c0f0fccc3ff300f0c000300c0c3f030ff0c030f0
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff313ccc40f313f0c400313c0c403313cf30f0cc3f330300c0ffc3fff00f030ffcc
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c08cc0230c08ffcd3cf340fcd30008fccd00334f0cd0cc3433f10ffc40c0d0fc3403cd
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c33cf03f3c3ccf0c33c0ccf00f3f3f3bcccef0f3bcf0ef303bc30ef033b0033
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1047108477
noncomputable def c612tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc000f0fccc03f303fcc3fc300ccc3f030000c0f0303f0c0f330
noncomputable def c612tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff03ffc0c3f03cfc3f3f03f3c3fcf03c3c3f0f0333c003f0
noncomputable def c612tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c612tlll c612tllr
noncomputable def c612tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc0c0c433cc3cf303fcc3c3303ccc0c0303c0c0c330fccc
noncomputable def c612tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4ff31003c403f10ccc4f331030c43c313f0c43f31
noncomputable def c612tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c612tlrl c612tlrr
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c612tll c612tlr
noncomputable def c612trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x8c0023cf343fcd3ff343ccd3f334f0cd0303430cd0333433cd
noncomputable def c612trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30e0cc3bcc0e00c38c30e3003bc00e00c08c30233c08cc0e
noncomputable def c612trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c612trll c612trlr
noncomputable def c612trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcef3f3bccce30f3bc3ce3033bc0ce33c3bcf0e0fc38ccce
noncomputable def c612trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c3fcf00f3033cf0cf3c0ccf0f33c00cc0c33c30cc00f3
noncomputable def c612trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c612trrl c612trrr
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c612t⟩
theorem c612tlll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlll.values = true := by
  decide +kernel
theorem c612tllr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tllr.values = true := by
  decide +kernel
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c612tlll c612tllr (by decide +kernel) c612tlll_closed c612tllr_closed
theorem c612tlrl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlrl.values = true := by
  decide +kernel
theorem c612tlrr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlrr.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c612tlrl c612tlrr (by decide +kernel) c612tlrl_closed c612tlrr_closed
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trll.values = true := by
  decide +kernel
theorem c612trlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trlr.values = true := by
  decide +kernel
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c612trll c612trlr (by decide +kernel) c612trll_closed c612trlr_closed
theorem c612trrl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trrl.values = true := by
  decide +kernel
theorem c612trrr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trrr.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c612trrl c612trrr (by decide +kernel) c612trrl_closed c612trrr_closed
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1047132477
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4cccf330c31c3c0c0c00c3c3003c3c0c
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b00e3fc7ff1c3c43f1cfc4cfd
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1047140477
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b00effc7c3d0fc73f13fc4cfd
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1047172477
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4c31f0c4331cf30fcc3333ccc0f33fcc
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff133f7cfd0fc73f1fcc40f1c3c4ff1
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3383cecf3b00e3ff7ffdc0080ce
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 1047180477
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c313f33fccf0c4cccffc0c0cc3c0030f0c00f0f3c3ccc
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c33b3cec008ffdfff700e0ff4cfdf3f4ff10fc73f1ffc73fd
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 1050252477
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c4cccf3330f10333cf030330f000c00f033c30cc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc00e300bc02c03bfcd000b3cdffc43cd3f37002
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 1050260477
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc00c70f13030cf0f3c00f000c0c30c3c0ccc
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033f00b002300b00e3f343cdcf340cdffc400dc337fcd
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1050268477
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf373f13fc7ff103c70f1f330fccff303f1
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3023c0bf02300bc023f37fcdc008302
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc033c3383cecf3b033
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1050300477
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf31030c403313c3303ff00c030fccc3f3c0f0f00f3c0c0f0000c03f300c3c033f0
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cfcf33f3c38fc02f003b00333000833cd03f340ccd0cfc40f0d00f34f002
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1050308477
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc3c3303ff00cfc00ff00c0300cf00f3c030f0000c0c0f03c3c0fcf0
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30023c0080fcd00f3433cd3000803f10cfc43fcc3f33033cc003c40ff1
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce30f3bcf0e03c38cf0e303383f023003833020f008fc0203c0bc00e
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3333cc03f330fcccf33f3ccfc033c00ccc03303cccc0f3
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1050332477
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c7cf030330f000c00f033c0ccc
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccc02f00b00e3ff7ffdffc43fdcff7002
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1050340477
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7cccf0c70f13030cf0f3c00f000c3c30c3c0ccc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033f00b002300b00e3ff43fdcff4cfdffc7c3df3f7ffd
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1050348477
noncomputable def c624tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc0ccf00f3c0fcf00c3c0f0f0000c000f0303c00cf0
noncomputable def c624tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff303ccc3f330f3cc0f03030cc33fc0fff00c030f0cc
noncomputable def c624tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c624tlll c624tllr
noncomputable def c624tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c008000230008300200ff433fd00fc433f10ffc43ffd
noncomputable def c624tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3038ff023003bc00e30c08f302330083c023f008cf02
noncomputable def c624tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c624tlrl c624tlrr
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c624tll c624tlr
noncomputable def c624trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33bcf0e0fc3bc0cef0c38330ef3038030e30c38cf0e
noncomputable def c624trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccffce000cf0033f0f38f3cef33383cce3f33bcfce
noncomputable def c624trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c624trll c624trlr
noncomputable def c624trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cccc333f0ccc0f33f30cc0333030cf0c33330cf0333
noncomputable def c624trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3c0fcfc3f3c3fcf0cf3f3ccf00f3f03cfccf3
noncomputable def c624trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c624trrl c624trrr
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c624t⟩
theorem c624tlll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlll.values = true := by
  decide +kernel
theorem c624tllr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tllr.values = true := by
  decide +kernel
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c624tlll c624tllr (by decide +kernel) c624tlll_closed c624tllr_closed
theorem c624tlrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrl.values = true := by
  decide +kernel
theorem c624tlrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrr.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c624tlrl c624tlrr (by decide +kernel) c624tlrl_closed c624tlrr_closed
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trll.values = true := by
  decide +kernel
theorem c624trlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trlr.values = true := by
  decide +kernel
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c624trll c624trlr (by decide +kernel) c624trll_closed c624trlr_closed
theorem c624trrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrl.values = true := by
  decide +kernel
theorem c624trrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrr.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c624trrl c624trrr (by decide +kernel) c624trrl_closed c624trrr_closed
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1050372477
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1ff300f10f333cc3f330f1
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c02cff4ffdfff7c02
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3cf38033033b0ce0f3b033
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1050380477
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c00f0c3c3cf0
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1f330fccff330f1
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c626tll c626tlr
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf033c3cf3cec03b0ce00ccf02300bc02fff43fdcff4ffdc00bf02
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1053444477
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c330f0cc003c4300c000c000f0303c000cc
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cf00330c0cfc00e30008000e300380033
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1059852477
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f1c3c000c00c0c3003c0c0c
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33000b002c0f80cdcfc4ff1ffc70cd
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1059860477
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c337002c0f800dcfc4ff1ffc40cd
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1059868477
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00803ec0f80cdcfc4ff1ffc70cd
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1059900477
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39ce2810000e8b8a04ad680038d0000b18c62e0056800954c0000000ca04002c5ce8b8000ae7462e0002800050c00000000601aab800018001540026660002ba318b8
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b540002e98aa30000483015a01c5cd4ad50003a5d01540000c0800281336a9015a01d1aa40003a3171500011739c5400039d1715000118c5c540028e2e735
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73589377) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46317462e7440388e2e8b9c00240018000), (unpackWindows 5 3 5 0xad2b5402a80028000), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73589377) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1059908477
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373f13fc7ff103c70f1f330fccff303f1
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0bf02ff370020f373cd3f34302
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3c3fb3feccf8f3efcf8033
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1059916477
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc03ff00f3c33cf00cfc030f0cc3c0c0f0000c33030f03c00cf0
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc4f3f1ff33000f100fc40ccc0f330f0cc0c03030ccfc330fccc
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8033ef3f34c002300fbc3cd03f3403cd30337c0cd30f34cfcd
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff33fcccc0f330fccf00330cccccf3ef0cf80f3ef3cf8f333
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcf0fc300), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1059932477
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0f80fdcfc4ff1ffc70fd
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1059940477
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f333c3103c70f03033c3000c0c3003c0ccc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e00cccfdf3f7002f0f40fd3fc7ff130f70fd
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1059948477
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f103c30f000c0c30f0c0c0c
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e00cf002c0f8c3ec3f4cfd3fc7ff103f7cfd
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1059972477
noncomputable def c637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc30f000c0c3003c03f0
noncomputable def c637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c637tll c637tlr
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tll.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tlr.values = true := by
  decide +kernel
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1059980477
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0f80fdcfc4ff1ffc70fd
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1059996477
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c333c0f0000c33030303c0300c
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4ffccfff303fccc3f30cfccf3f333fcc
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ef03f4c002300fbf3f10cfc733f13cfc4c0fd
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcf0033c0ff8c3fef0ff833f3
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1063052477
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330c31c3c300c00c3c3003c0c0c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b03effc4ccd0fc73f13fc7ccd
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1063060477
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1f33003130c70f03033c3000c0c3003c0ccc
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f80333337ccdc00b00d0337ff1cfc4ff100370cd
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1063068477
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc30c70f000c3c3003c0c0c
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c0fbff10fc73f13fc4ccd
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1063100477
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca0400039ce2812b5a01ba340002c6318b8015a0025531aab8000281000ae7462e0002c5ce8b8000a37462e0002800050c00000000601572800018001540026660002ba318b8
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b540002e98aa300004832b5401ba974002ba2e735015a3745cd40550000302000a04cdaa40003a31715000118c5c5400045ce715000118b8a05aab80037150000e745c540568dd46a9
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61006465) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2318ba3173a23745d1745ce00dc00240018000), (unpackWindows 6 3 5 0x1aab80ad2b5402a80028000), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61006465) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1063108477
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f1f330c31c3c4c0cf0300f000c3c30c3c0ccc
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80330cfb33e3cfbccdc00bff1cfc4ff1333703e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1063132477
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330c31c3c0c0c00c3c3003c3c0c
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f7002c0fbff10fc73f13fc4cfd
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1063140477
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b03effc7c3d0fc73f13fc4cfd
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1063148477
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002c0fbc3effc4cfd0fc73f13fc7cfd
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1063172477
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30c31cf33ccc0f30fccc330c0c03300f000c3c30c3c0ccc
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8033c0fb00200f80fe33f7ff130f73f1c3c43f13fc7cfd
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1063180477
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c7fcc30c70f1f330c0c33300f000c3c30c3c0fcc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c0fbffdc00b0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1063188477
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc30c40f1c3c0c0c00c3c3003c0ccc
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe00cc3fecff8ffef3f70023fc7ff133f703e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
