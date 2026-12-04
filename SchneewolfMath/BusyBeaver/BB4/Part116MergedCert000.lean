import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c0M : Machine 4 := unpackMachine4 20638593217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fc0ce00c800e000c0c10f040f000c0c3000040cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 158609297
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333040cc1c330400c1c0c04c301c030700010c0300001c0cc000300c0c0033030cc00301
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f0c033300cc0030000f00030300f030e00038030e003c800cdc03340032c03c8c30e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 158609477
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10330400013ccf3f33c00c04303cfc0f3f030000c0303000cc0333c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c03fc3c8000e00c3bf032003c800323c337f0cd3c0c8f0f2
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 158609497
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0004303c000070330000c0303000cc3c330
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3070cc1f330700c1c0c07c301003040cc1
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c3tll c3tlr
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f00f0c03f300cf0030000f00030300f030e00038030e003cb00cd000cb0032c03cbc30e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 158617297
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0400100c0c303030301
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000c0f203370cd00cb0f2
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 158617477
noncomputable def c5tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ead9969b0aa6a01da6c20ea80769b0aa6b665a6c2a9a800048c00000000602a938000180860e00006020ea800048c
noncomputable def c5tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806a9ada764cc83ab69d9332a9ad9964cc83ab69da6c2a9a80764cc83aa01d93320ead9964cc
noncomputable def c5tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927786158512) c5tlll c5tllr
noncomputable def c5tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80000c2983ab6659896a9ada7662583ab69d98960ea80766257552000ec7410c0003b1daa6a01d9896a9ad996625
noncomputable def c5tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d533b32d55d54b2ccb55041ccb32d541070eccb55002169d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c5tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2241423161) c5tlrl c5tlrr
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869149) c5tll c5tlr
noncomputable def c5trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ced3b557552cb4ed5410732d3b554d533b4ed541070ed3b55041d3b32d553548ed3b5575523b4ed55354b2d3b55
noncomputable def c5trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41c000eb693548003ada7552000eb6810c0000382002001d9d85354800038275520000e08002000050e
noncomputable def c5trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70681181013) c5trll c5trlr
noncomputable def c5trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548ed3ada4d533b32b69d54ceccada041d3b32b69d54b2ccada75523b32b681070eccada4d52cb32b6810732ccada
noncomputable def c5trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a04dd54ced3ada041d3b4eb6810732d3ada041c3b4eb69354b2d3ada7552cb4eb69354ced3ada
noncomputable def c5trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563168474) c5trrl c5trrr
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372442) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 8 3 5 0x4310756a9a8010041ceaa53548000), c5t⟩
theorem c5tlll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlll.values = true := by
  decide +kernel
theorem c5tllr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tllr.values = true := by
  decide +kernel
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927786158512) c5tlll c5tllr (by decide +kernel) c5tlll_closed c5tllr_closed
theorem c5tlrl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlrl.values = true := by
  decide +kernel
theorem c5tlrr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlrr.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2241423161) c5tlrl c5tlrr (by decide +kernel) c5tlrl_closed c5tlrr_closed
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869149) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trll.values = true := by
  decide +kernel
theorem c5trlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trlr.values = true := by
  decide +kernel
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70681181013) c5trll c5trlr (by decide +kernel) c5trll_closed c5trlr_closed
theorem c5trrl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trrl.values = true := by
  decide +kernel
theorem c5trrr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trrr.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563168474) c5trrl c5trrr (by decide +kernel) c5trrl_closed c5trrr_closed
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372442) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 158617497
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01000700100c0c3030f0301
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038003c00c0f203370cd00cb0f2
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 158633217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30300c800e000c0c100c0c3000040cd
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 20638665217
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c03f033800e303800303f40c10f040f000c0c300004032
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 24478665217
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200f40fd33f400100c0c30f0c00c1
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0c03f30fc0030038c0ef0380c3
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 23198673217
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330fc00e033800303040fd00c0c300004032
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 24478673217
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc00e000c3c303040fd00c0c300004032
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 158689217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0c0ce00c800e0f380c10f043f000c0c3000040fd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 158697217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c03200380ce03043c100c0c3000040fd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 158705237
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00040c1c304ccc00c0c30c033ccc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000cff200c83f2cfcbff2
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 158705257
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c13333ccc00c0c30f030001
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fff200380030fcb3f200c8cf2f3c8ff2
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 158705277
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf33000100c0c303333001
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc03ffc800e0fcb3f23fcb00e
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 222609217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380030cc83cd00c800e0304cf03fc033000c0c303cc00cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 222617297
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c00e000c0f2c334032c3cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 222617477
noncomputable def c19tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9ada769b003ab69da6c00ea80769b0aa6b665a6c00ead9969b0aa6a00012301aa800048c00000000602a93800018004320000602a9a80769b0
noncomputable def c19tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6a01d98953548003b1d7552000ec775548003b1daa6b69d93300eada764cc03aa01d9332a9ad9964cc03ab66593300000003201
noncomputable def c19tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927691785420) c19tlll c19tllr
noncomputable def c19tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db5041aada7662500016659ce40005a7673906ab6659896a9ada7662506aa01d9896a9ad99662503ab66598940eada76625
noncomputable def c19tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d533b32d57554b2ccb55001ccb32d5400d32ccb5500343b32d55354b2ccb5575523b32d575548eccb55001c3b32d55d54b2ccb55
noncomputable def c19tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372565) c19tlrl c19tlrr
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62948599333) c19tll c19tlr
noncomputable def c19trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd552cb4ed540070ed3b554d52cb4ed55d54b2d3b554d523b4ed55d548ed3b55d5533b32d540074eccb5500353b32d575548ed3b55
noncomputable def c19trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2000032a93548000382d5520000e08002000050e001d3b4ed540080003b654d533b4ed55d54ced3b55d5533b4ed540005996769
noncomputable def c19trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1932344149) c19trll c19trlr
noncomputable def c19trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75533b32b69d54b2ccada001ccb32b69354ceccada75523b32b680070eccada7552000eb6800d0003ada4d523b32b69354b2ccada
noncomputable def c19trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a04d354ced3ada75533b4eb680074ed3ada4d52cb4eb69d54b2d3ada4d523b4eb69d548ed3ada001c3b4eb6800732d3ada
noncomputable def c19trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961675482) c19trrl c19trrr
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869082) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 10 3 5 0xd035503ab54d4008000ed552eaa53548000), c19t⟩
theorem c19tlll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlll.values = true := by
  decide +kernel
theorem c19tllr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tllr.values = true := by
  decide +kernel
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927691785420) c19tlll c19tllr (by decide +kernel) c19tlll_closed c19tllr_closed
theorem c19tlrl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlrl.values = true := by
  decide +kernel
theorem c19tlrr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlrr.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372565) c19tlrl c19tlrr (by decide +kernel) c19tlrl_closed c19tlrr_closed
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62948599333) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trll.values = true := by
  decide +kernel
theorem c19trlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trlr.values = true := by
  decide +kernel
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1932344149) c19trll c19trlr (by decide +kernel) c19trll_closed c19trlr_closed
theorem c19trrl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trrl.values = true := by
  decide +kernel
theorem c19trrr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trrr.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961675482) c19trrl c19trrr (by decide +kernel) c19trrl_closed c19trrr_closed
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869082) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 222617497
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c3030f3301
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038003c00c0f2c334032c0cb0f2
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 222633237
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8cc103370cd30300c100c303030c30c1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c03800303cb0f2003b003
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 222633257
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3030300c1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c00303cb0f2003b003
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 222633277
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c3030330c1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c00303cb0f2003b003
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 222633297
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c003c3c800ec00c03203370cd030403030c0c0cc3040f2
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 222633457
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc337c0100c0c3030f00c1
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c00303cb0f2003b003
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 222633497
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3030f30c1
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0f003c3c800e000fc03
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 222697297
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f73c13f040fd03070c100c0c3030303c1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0030c0f303033b0ce03cb0f20038003
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 222697497
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f40323f07fc103f70c10f04c3c00c0c3003073c1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f0ce000c00e03cb0f2033b003
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 222705237
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c30c033ccc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000cff200c83f2cfcbff2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 222705257
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fff200380030fcb3f200c8cf2f3c8ff2
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 222705277
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3300c100c0c3033330c1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300c00ecfc8ff2ffcb00e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 222713237
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c803203f70fdc0c80c1c304c3000c30303030cc1
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3cc0cf030f0f003300f0cec0380ce000c303
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 222713257
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80fdc3f4032c0040c100c0c3030330c1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf030f0f3c3c00c303033b0ce000f303
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 222713277
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0fd00cb03203070c100c0c3030300fd
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf030f0f3c3c00c303033b0ce000f303
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 222713297
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0fd00c80f203070c100c0c3030300fd
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf030f0f3c3c00c303033b0ce000f303
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 222713457
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3f4032c0c80c1c304c3c00c0c30f0040fd
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fc0c3c3cf0c303cc0c003033b0cec00cf03
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 222713497
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c800e00cb03203cb0c103f4c3c00c0c3003070fd
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fc0c3c3cf0c303cc0f003c338003f00cf03
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 20958593217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3343cd00040c10f04cf00fc0f3000c0c3003c0ff0
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc30300fc33f03383ce0cc800e0c38003
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 478609217
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003830e00c80cd0f343320004cf03fc033000c0c303cc00c1
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 478617297
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c0c303030c01
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3c800e000f03203370cd00c80f2
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 478617477
noncomputable def c41tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a9ada769b003aa01da6c2a9ad9969b003ab665a6c004d8000ca800000000602a938000180aa6a0001232a9a80769b0
noncomputable def c41tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8040eada764cc03aa00013900ead9964ccaa6a01d93300ea80764ccaa6b6659332a9ada764cc
noncomputable def c41tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63042972080) c41tlll c41tllr
noncomputable def c41tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeada76625aa6b66598940ead996625aa6b69d9896a9a807662500000cd9c453548003b1d7552000ec740ea8076625
noncomputable def c41tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d533b32d55d54b2ccb55001ccb32d540070eccb55000169d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c41tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c41tlrl c41tlrr
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1376769) c41tll c41tlr
noncomputable def c41trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ced3b557552cb4ed5400732d3b554d533b4ed540070ed3b55001d3b32d553548ed3b5575523b4ed55354b2d3b55
noncomputable def c41trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d523b32b693548003ada7552000eb68002000050e00080066db5354800038275520000e08002000adc2
noncomputable def c41trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961704277) c41trll c41trlr
noncomputable def c41trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d548ed3ada75533b32b680074eccada4d523b4eb6800732ccada001c3b32b69354b2ccada7552cb32b69354ceccada
noncomputable def c41trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a04c0074ed3ada001c0066b69354ced3ada4d52cb4eb69d54b2d3ada001ccb4eb69d54ced3ada
noncomputable def c41trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894595290) c41trrl c41trrr
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563139802) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x19b4ed665803b4ed365a63b4e76632cc1d9800280018000), (unpackWindows 7 3 5 0x756a9a800e75529aa40020000), c41t⟩
theorem c41tlll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlll.values = true := by
  decide +kernel
theorem c41tllr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tllr.values = true := by
  decide +kernel
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63042972080) c41tlll c41tllr (by decide +kernel) c41tlll_closed c41tllr_closed
theorem c41tlrl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlrl.values = true := by
  decide +kernel
theorem c41tlrr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlrr.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c41tlrl c41tlrr (by decide +kernel) c41tlrl_closed c41tlrr_closed
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1376769) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trll.values = true := by
  decide +kernel
theorem c41trlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trlr.values = true := by
  decide +kernel
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961704277) c41trll c41trlr (by decide +kernel) c41trll_closed c41trlr_closed
theorem c41trrl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trrl.values = true := by
  decide +kernel
theorem c41trrr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trrr.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894595290) c41trrl c41trrr (by decide +kernel) c41trrl_closed c41trrr_closed
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563139802) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 478617497
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0303c80cd00c800e00343010304c3c00c0c300004c0d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 478633217
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030c380030cc83cd00c800e0304ff00004f3000c0c3033c00cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 20958665217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c80c10f040fd03c0cf000c0c303cc0001
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0030c0c03f3c380ce0038c0e0c38cce
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 23518673217
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c103f43fd33c0ff000c0c303cc0001
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0f38003003830e0338303
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 478689217
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13fc00010304cf000c0c303cc03f0
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303383ce000c00e0ff40320cc830e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 478697217
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00040c10f04cf000c0c303cc0ff0
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000c30e00c833200380ce
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 478705237
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013333ccc00c0c30c030001
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fff200380030fcb3f2c3f4032c0c8ff2
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 478705257
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30703d3007c010307ccc0007c0c00c0c303333001
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0033fcbff2003bcf20fcb032c3f403233cb3f2
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 478705277
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33030cc3c330300c0f3c33cf00f03030f00ccc333300f0c000300c0c33030cf0c330f0
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd333f403fd303f43c3d003f40cfd0c0f400c1000f400010cf30f3cc030040c3d
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0ef00380c0e000380ff20ffc8c00e00fc8c332003c8cc32300c80c3200cc833f2
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30300c0c33030f00c30033c00cfc03f333bc0ce3333800ce30c3bc30e303380003
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 478713237
noncomputable def c51tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c51tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c51tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c51tlll c51tllr
noncomputable def c51tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c51tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c51tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c51tlrl c51tlrr
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c51tll c51tlr
noncomputable def c51trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff40fdc0f433dccf70fd
noncomputable def c51trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b3f2003b0f20ccb33203c83f2
noncomputable def c51trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c51trll c51trlr
noncomputable def c51trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3cecc380cec33b3ce
noncomputable def c51trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cc0cf03030ccc3
noncomputable def c51trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c51trrl c51trrr
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tlll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlll.values = true := by
  decide +kernel
theorem c51tllr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tllr.values = true := by
  decide +kernel
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c51tlll c51tllr (by decide +kernel) c51tlll_closed c51tllr_closed
theorem c51tlrl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlrl.values = true := by
  decide +kernel
theorem c51tlrr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlrr.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c51tlrl c51tlrr (by decide +kernel) c51tlrl_closed c51tlrr_closed
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trll.values = true := by
  decide +kernel
theorem c51trlr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trlr.values = true := by
  decide +kernel
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c51trll c51trlr (by decide +kernel) c51trll_closed c51trlr_closed
theorem c51trrl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trrl.values = true := by
  decide +kernel
theorem c51trrr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trrr.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c51trrl c51trrr (by decide +kernel) c51trrl_closed c51trrr_closed
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 478713257
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c004f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d0cf733d03070c10c073013c073c1
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c3b0f20fcb3f20ccb332cff4032c0c80f2
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30c0f3030f38003c00c0c3
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 478713277
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc004c013330fcc0004ff03030f3000c0c3033c0f0c
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff433dccf40fdc30403dcc04f01030703d
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30ecfc800ec0380f2c3c833200cb032ccc83f2
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3300cf03cf38003c00c0c3
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 479129537
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c100040c10ff00fc33f0ffc30f03f03fc0f3000c0c3033c0f3c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33c0ccc3300c3ce000c3030c3833200383fd0cf40fd00c80ce
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 479129577
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d0cf400133f0ffc0304ff030f0f3000c0c3033c0f3c
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c303000cc033c0c30e03383320ff403200383ce
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 479169217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc803d0cf40c100c00f000043c1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3033c0c003003830e0338c03
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1759185217
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303f00e03c800e000ccc100f400100c30300304032
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 14559185217
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff403200f433d33f7ff00007f3000c3c30f3c00c1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3c0ccc33f0c003300c30e03c800e0f38303
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1759193217
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300c0c3c0380f2003800300f40c1330400100c30300c04032
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 542617237
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03003803203cb00e33043010304c3000c303030300cd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 542617257
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc370c1cf0700dcc04f01c004c010c040c1
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333203cb03230c83320f373cd03370cd3334032
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0c003c00c3030c380ce0fcb3f200383ce
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 542617277
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370c10c3730dcc04f01c004c010c040c1
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f200cb03233343cdcf34c32
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c003c00cc03cc3b0ce003b00e0c3b3ce
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 542617457
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc04f00100c04303c000c03030cc0c3303c
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f20003bc03200337c0cd000c800f2
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 542617477
noncomputable def c64tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeada769b0000e002b702a9ad9969b003ab665a6c2a9ada769b0aa6a0001232a9a80769b000000000602a938000180aa7200006000ea80769b0
noncomputable def c64tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9548003b1d4d52000ec7400000032010000add88040005996711aa6b69d93300eada764cc03aa01d9332a9ad9964cc03ab665933004a800a4ec
noncomputable def c64tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927691785420) c64tlll c64tllr
noncomputable def c64tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeada7662500016659ce40ead996625012b69d9896a9ada7662503aa01d989404ad9966250000056ec7404a8076625aa6a01d9896a9ad996625
noncomputable def c64tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ccb32d54954b2ccb554d52cb32d55d54b2ccb5575523b32d540070eccb5500083b32d549548eccb554d523b32d5400232ccb55
noncomputable def c64tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94857017) c64tlrl c64tlrr
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015547636509) c64tll c64tlr
noncomputable def c64trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1354b2d3b557552cb4ed55d548ed3b55001c3b4ed54954b2d3b55001d3b32d549548ed3b5525533b32d55354ceccb5575533b32d553548ed3b55
noncomputable def c64trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x80001439d548003b654d520000e080000150382001d3b4ed549548003b6525533b4ed55354ced3b5575533b4ed553548003b65
noncomputable def c64trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1932344149) c64trll c64trlr
noncomputable def c64trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d54ceccada001d3b32b69d54b2ccada001ccb32b69354ceccada75523b32b680070eccada4d52000eb69d548003ada4d523b32b69354b2ccada
noncomputable def c64trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a04dd54ced3ada001d3b4eb68002015bada7552cb4eb6800732d3ada75523b4eb680070ed3ada4d52cb4eb69354ced3ada
noncomputable def c64trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368401114) c64trrl c64trrr
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 641158089898) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 619498325) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x15bb4ed665803b4ed365a63b4e76632cc1d9800280018000), (unpackWindows 9 3 5 0x1d5aa6a02540073aa94d524aa40020000), c64t⟩
theorem c64tlll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlll.values = true := by
  decide +kernel
theorem c64tllr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tllr.values = true := by
  decide +kernel
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927691785420) c64tlll c64tllr (by decide +kernel) c64tlll_closed c64tllr_closed
theorem c64tlrl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlrl.values = true := by
  decide +kernel
theorem c64tlrr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlrr.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94857017) c64tlrl c64tlrr (by decide +kernel) c64tlrl_closed c64tlrr_closed
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015547636509) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trll.values = true := by
  decide +kernel
theorem c64trlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trlr.values = true := by
  decide +kernel
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1932344149) c64trll c64trlr (by decide +kernel) c64trll_closed c64trlr_closed
theorem c64trrl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trrl.values = true := by
  decide +kernel
theorem c64trrr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trrr.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368401114) c64trrl c64trrr (by decide +kernel) c64trrl_closed c64trrr_closed
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 641158089898) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 619498325) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 542649237
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300c800ec0380c13304c3000c303030300fd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 542705237
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd30304cfc10f330cf0c0c33000c1c0fc03f303fcc03030000c300303c0c0c00c
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf033000c0f03c0f3b000e00f38000300fc80c320f0c80032033f43cfd0c0c8000e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 542705257
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fdf00f400fdc0307c00100304c03dcc333f00c0c3333030000c030303c033f0cc
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300030003800033cfcb03f2f0fcbf3f2fc3cb30f23c3cbc032000cb00320c3c803f2
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 542705277
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c3f2003b00e03040fd00c0c303330032
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 734089457
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002300800e30040c100c0c3000f00cd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 735689457
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0ff0ffc3c3000c303030c0cf0
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3073fc03f30fc0ff0c01
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3f3703233c83cd03370cd33373cd
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf0330f3b3ce00ccc33
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 3295393217
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c10f04cf000c0c3003c0001
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c333003c0ce0f340320038033
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 16095393217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c13034c0100c0c3033c00c1
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03300fc00e0f373cdc0c8033
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16095713217
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf370cd30340cd33340c1ffc0c01f3c003030c0cf03fc30c1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcf3300fc0ff0ccc033c0cc3ce33c800ecf3b333
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 733017297
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000300c1
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 2013497217
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 3293497217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 4573497217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 5853497217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 8413497217
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 9693497217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 10973497217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 12253497217
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 14813497217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 16093497217
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c2c337002030800e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 17373497217
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cf0c230080c200380cd03070c1cc0403030c03013c070cd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 21213497217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430103043c133c03f000c0c3003c0ff0
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33300fc0ff03383ce03083c20038033
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 22493497217
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 23773497217
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 734617297
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033003803303c80cdc3370f203073013c04c0c00c0c300c070c1
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 734617477
noncomputable def c90tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab69da6c2a9ad9969b003ab665a6c2a9ada769b0002200032a2a9a80769b000000000602a938000180aa6a00012300ea80769b0
noncomputable def c90tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2552000ec74000000320100000ce88040005996711aa6b69d93300eada764cc03aa01d9332a9ad9964cc03ab665933004a80004e4
noncomputable def c90tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927691785420) c90tlll c90tllr
noncomputable def c90tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab69d98940ead996625012b69d9896a9ada7662503aa01d989404ad9966257552000ec7404a8076625aa6a01d9896a9ad996625
noncomputable def c90tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d52cb32d540070eccb550008cb32d54954b2ccb5525523b32d553548eccb55000169d9ce40000019d4500083b32d55d548eccb55
noncomputable def c90tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c90tlrl c90tlrr
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869149) c90tll c90tlr
noncomputable def c90trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c3b4ed549548ed3b554d523b4ed55d548ed3b554d533b32d55d54ceccb55001ccb32d540024eccb5525533b32d540074eccb55
noncomputable def c90trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x800014380074ed3b5525520000e09354800038225533b4ed55354ced3b554d52cb4ed55d54b2d3b55001ccb4ed55d54ced3b55
noncomputable def c90trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 641211382613) c90trll c90trlr
noncomputable def c90trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d3b32b6800732ccada4d533b32b69d54ceccada001c3b32b69354b2ccada7552000eb693548eccada75523b32b69d54b2ccada
noncomputable def c90trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a24dd54ced3ada001d3b4eb680020019aea7552cb4eb6800732d3ada75523b4eb680070ed3ada4d52cb4eb69354ced3ada
noncomputable def c90trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368401114) c90trrl c90trrr
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869082) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015600888661) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x3369daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 9 3 5 0x1d5aa6a02540073aa94d524aa40020000), c90t⟩
theorem c90tlll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlll.values = true := by
  decide +kernel
theorem c90tllr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tllr.values = true := by
  decide +kernel
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927691785420) c90tlll c90tllr (by decide +kernel) c90tlll_closed c90tllr_closed
theorem c90tlrl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlrl.values = true := by
  decide +kernel
theorem c90tlrr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlrr.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c90tlrl c90tlrr (by decide +kernel) c90tlrl_closed c90tlrr_closed
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869149) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trll.values = true := by
  decide +kernel
theorem c90trlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trlr.values = true := by
  decide +kernel
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 641211382613) c90trll c90trlr (by decide +kernel) c90trll_closed c90trlr_closed
theorem c90trrl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trrl.values = true := by
  decide +kernel
theorem c90trrr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trrr.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368401114) c90trrl c90trrr (by decide +kernel) c90trrl_closed c90trrr_closed
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869082) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015600888661) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c91M : Machine 4 := unpackMachine4 734617497
noncomputable def c91tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa6fc6726c2e9bf19c9b0aa6e01f26c2e9b807c9b003abc6726c2e9b800048c002200036a2e93800018000000000602a938000180aa6e00012300ea807c9b0
noncomputable def c91tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9bf27c4ccba6fc9f1332a9bf19c4ccba6fc6713300eaf27c4ccaa6e01f1332e9b807c4ccaa6fc9f26c2e9bf27c9b003aa01f13300eaf19c4cc
noncomputable def c91tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63068162480) c91tlll c91tllr
noncomputable def c91tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12bc6718940eaf19c62503aa01f1896a9b807c625ba6e01f1895d548003e1d4dd2000f87400071987110000000c804000037c2012552000f87404a807c625
noncomputable def c91tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x70f8cc550008ce3315400072787390000006f9140020f8cc55aa6fc9f1896e9bf27c625ba6fc67189404af27c62503abc9f18940007198739
noncomputable def c91tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2928078865957) c91tlrl c91tlrr
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19998442732) c91tll c91tlr
noncomputable def c91trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dd2ce33974954cf8ce5d4dd23e33974954b38ce5d7552ce339740074f93c5525523e339740070f93c5500093e331540074f8cc55001cce4f155d548f8ce5d
noncomputable def c91trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1374cf93e5d00080001439374b393e5d25533e4f975d54cf93e5d4dd23e4f974954b393e5d4dd33e339749548f93e5d75523e4f975d54b393e5d
noncomputable def c91trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015631035997) c91trll c91trlr
noncomputable def c91trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d548003bf34dd2000efcc95480003834dd20000e0c000000a893001cce4eb880074f93ae2001cce32b880074f8cae2001c3e4eb88002001baf2
noncomputable def c91trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d54cf93bf34dd33e4efcd3748f93bf37552ce4efcd374b393bf375533e32fcd374cf8cbf34dd23e32fcdd54b38cbf34dd2ce32fcdd548f93bf3
noncomputable def c91trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563926515) c91trrl c91trrr
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895353058) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1933102165) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe4f9c67003e001b9f26ce4c7c9cf8c67183e300018000), (unpackWindows 10 3 5 0x2e9bd53703aa025400726e975524aa40020000), c91t⟩
theorem c91tlll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlll.values = true := by
  decide +kernel
theorem c91tllr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tllr.values = true := by
  decide +kernel
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63068162480) c91tlll c91tllr (by decide +kernel) c91tlll_closed c91tllr_closed
theorem c91tlrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrl.values = true := by
  decide +kernel
theorem c91tlrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrr.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2928078865957) c91tlrl c91tlrr (by decide +kernel) c91tlrl_closed c91tlrr_closed
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19998442732) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trll.values = true := by
  decide +kernel
theorem c91trlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trlr.values = true := by
  decide +kernel
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015631035997) c91trll c91trlr (by decide +kernel) c91trll_closed c91trlr_closed
theorem c91trrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrl.values = true := by
  decide +kernel
theorem c91trrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrr.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563926515) c91trrl c91trrr (by decide +kernel) c91trrl_closed c91trrr_closed
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895353058) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1933102165) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 5854937217
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e303803303040cd00c0c300c040f2
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 8414937217
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e303803303040cd00c0c300c040f2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 18654937217
noncomputable def c94tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe739084000027620100003b6104400580009980000000060091a80001806c6a00006000000003201
noncomputable def c94tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21b8739cd5ad6b9ce73500118739cd4086b9ce73500016c390840000013b2d0010e739cd50d6b9ce735
noncomputable def c94tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102556705) c94tlll c94tllr
noncomputable def c94tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x435a3b61cd40040ed8735021a3b61cd50d6db0e7356b5b8739cd40045b0e735021b6c39cd5ad6db0e735
noncomputable def c94tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x80000c390d88003b556b62000ed55ad68076c45000801db1140868076c45435a01db1140488003b55
noncomputable def c94tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844301367093) c94tlrl c94tlrr
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1157193590581) c94tll c94tlr
noncomputable def c94trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x435b8739ae800461ce6ba021b8739ae90d6b9ce6ba6b5a0000c3800439ce6ba021ae739ae9ad6b9ce6ba
noncomputable def c94trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5a3b61ae80868ed86ba435a3b61ae9ad6db0e6ba00116c39ae8086db0e6ba435b6c39ae80040ed86ba
noncomputable def c94trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844388357818) c94trll c94trlr
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6b5a001a2dc08680068b7435a001a2ddad88000a9b01220002a6d0d88000a9b0008001a2ddad680766e2021a01d9b890d680766e20008004db6808680036da435a000db69ad680036da001001d9b880000006593
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18924700494) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1157091033870) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1db001d8009db0ec39ce7380018000), (unpackWindows 9 3 5 0x35b143620245ad6a1ad021a00200020000), c94t⟩
theorem c94tlll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlll.values = true := by
  decide +kernel
theorem c94tllr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tllr.values = true := by
  decide +kernel
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102556705) c94tlll c94tllr (by decide +kernel) c94tlll_closed c94tllr_closed
theorem c94tlrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrl.values = true := by
  decide +kernel
theorem c94tlrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrr.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844301367093) c94tlrl c94tlrr (by decide +kernel) c94tlrl_closed c94tlrr_closed
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1157193590581) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trll.values = true := by
  decide +kernel
theorem c94trlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trlr.values = true := by
  decide +kernel
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844388357818) c94trll c94trlr (by decide +kernel) c94trll_closed c94trlr_closed
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18924700494) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1157091033870) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 21214937217
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf340f203043c10334cf03fc0f3000c0c3003c0301
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3f380330ccc0ce333830e0038c0e3c383ce
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 5855097217
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00cf033c3cb0cd03c800ec304f01030430100c0c30cc040cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 10975097217
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c800e00cc0c100c0c300c040cd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 12255097217
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e00cc00f03040cd00c0c300c040f2
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 22495097217
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c800e00cc0c100c0c300c040cd
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 23775097217
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203040cd0f34ff000c0c3033c0301
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc03300380ce0f38333
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 733505237
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fc33f033c00f0c3c3cf03cc0330ccc0c3000c3030f0c3f30
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cf30ccc0f30fcc033330c3c30c0c003300c0c330cc
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e003b00ecc08fcd0c08f020f370cd3334fc10f073c103373cd
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf3333ccf0f330cc033c0cc3ce033b0cecf38333
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 733505257
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3030300c1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 733505277
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ecc08f0200cf00203370cd030403030c0c0cc304302
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 733505297
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3003b3023c08033c3370c10334c0c00c0c300304302
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 733505437
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c00304303c3cfc0fff00ccf03f303c3c0f030000c030300ccc0fcf0
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0cf303c380033030cc03020003833cd0c3340ccd0ff34030e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 733505457
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040cdc337c0100c0c3030f00c1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc08033
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 733505477
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080cdc3340c100c0c3030f30c1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc08033
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 734785217
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf30e00cf00e0cc800e0c380cd0304cc13cc003030c3c30fcc0ccd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 5854945217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0c100c0c3003040cd
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303fc0e33cbcf20038033
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 18654945217
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf00ccc03f30000c03030fc0c0f0f0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0333433cd3cf3400cd3ffc3fff000304f0cd
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc38f30e03c383f0e00038f00e00cc830f20f3c8330e
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3fccc303f030fcf3333c0cc0c330cccc3f33
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 735105257
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf55000020101ea0001592afa8000564abea01e9592aa88000cb0000000006008748000180002200032c2aa8807acd8
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa200003823d543d67515f550f59d457d54000e5a4f550019d450000000c8054438003d2500000067515f550019d45
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153120793089) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc89301ebace9eaaafaeb3a7aa510e000120c07a833a7aa0008000183aaa9000060eaa8801eac7aafa833a7aa
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d5e3d66badf578019aeb3d5e3d66bac0038019aeb7d543d5a24cf55000c8cb7d54003232cf578019aeb
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053625247891) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3384194) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7a1eb200640018000), (unpackWindows 10 3 5 0x2afa80f57d5e7abdf551eaa510e001eaa20000), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153120793089) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053625247891) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3384194) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 735105297
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03333cc00e3ccbf3200cc33203370cd030403030c3c0cc307332
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 735105337
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cc0cd0cc800e3033c0c00c0c3000300c1
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 735105357
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33200380330304c0d00c0c30f0300cd
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 735105537
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c0c3033c3c3c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce00cc3330cc800e0f040cd0f340ce
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 735105557
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333cc00e33343320c3bf3c0304f3000c0c30f0f00cd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 735905237
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc13c300c1ffc3cf0cfc0c0cfcc33303cc0c3000c3030f0c30f0
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f300cf0cecf38c330c3800ec038fcd0334ccd0ccb30e
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 735905437
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc3320334ccd3f3400e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 734169257
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xe000cf00023000830023000400c1000c030300c03000fd
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 735769257
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x84a7510074cf7d81d84a7400001da4c0000090074cf7d80000054000001f300000000000000c00a75a7400000030029d6970000002830084a7400001da4c
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x84a0001d374f6129d68000001d1d0000001d33df84940021280000004010000210074cf29f2129d8401d33ca7c75a5ca000000100400000000000c401
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 9070970931836) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75a5ca0000074c48084a10000000702000004000000303a129d6800000d77502129d1d33df8515d84a7474cf7e14500000000001f8555a5ca10000000702
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x76129d1d33d845ac00000000003151302129d1d33d845ac00000001d33d88629d6970001d33ca800008400074cf2a84a75a0074cf617800000074cf60903
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 583290918654738) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 753810328603909437) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 6 0x1d30074cf000007000000), (unpackWindows 10 4 6 0x84a76100002176129d02129d84a75a29d69729d84a00084a75a5ca000000), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 9070970931836) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 583290918654738) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 3) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 753810328603909437) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 734169277
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c0200380c100c0c3030300fd
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 8414177217
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f3c008000e0c038303d003f4f001000c0303000307c002
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 8415777217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f7c03200304303d0f0f4f0013f0040c30000c030300f0c0ff01
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f0f0303833ce0ff3bcff23ffc8fcf2f3cc8f0f2f0fc8000e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 3295473217
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133c3cf0c0040f000c0c30f0c30f0
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f7fc10f073c13f0703d
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c124tll c124tlr
noncomputable def c124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033033b0ce00cc032cff4ffdfff400e
noncomputable def c124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333ff330ccf3333cccc0f
noncomputable def c124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c124trl c124trr
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124trl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trl.values = true := by
  decide +kernel
theorem c124trr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trr.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c124trl c124trr (by decide +kernel) c124trl_closed c124trr_closed
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 3295793217
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c307cf03fc3c3000c0c3033c3ff0
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f2fff403203c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc333ff38033c0cc3cecf3800e3fcbff20338fce
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c30fcc3cc0f3ccff33f03cf0f
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 16095473217
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c1f0f40fd33c3cf000c0c30f0c3c01
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff00380333ff7ffdc0cbc33
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 16095793217
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307ff0f0040c133c3cf000c0c30f0c0ff0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ffdfff703233f7cfdff07c3d03f43fd
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330ccffce00ccc330f3b3ce003b00ec338fce
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3ffcccc3ff0fff3f
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 25052913257
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3bcfdcff70fdc0f40fd33f40c13f33fcc333003030c3c30f3330c1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcf03330cc3f33fcc0ff
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 25052913277
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec038cfd03040fd3ff7ff03333c3000c0c30f3c0fcc
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fcc33cf380333ccfc3f
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 25052913457
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdfff7c3d03f4cfd33f0ffc00c0c30f0c00c1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f00cfc330fcc0ff
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 25052913477
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ffc0e00cc3f303040fd00c0c3033f000e
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 733105457
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0ff00c130f4ff000c0c3033c00fc
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00cc00e0ff4ffd0f080ce
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 3293585217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f400100c0c300304002
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 4573585217
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0fd00c0c3003043c2
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 5853585217
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038033003c0fd00c0c3003043c2
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 9693585217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc0c103f400100c0c300c04002
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 16093585217
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f40fd33f4ff000c0c3033c00c1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33303fc3ce0f0800e0338033
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 17373585217
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c3f4c020f0b0c100c0c3003040fd
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff0330038c0e00cc03f
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 734705237
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc00e00ccff20fcb3f2ffc80fd03070c1333003030c300cf3330fd
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 734705257
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfff200380330fcb3f200c8cf2f3c8ff2
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 734705277
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf3ce00ccc33c03b0ce3ff43f200383ce
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 3295185217
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c307cf03fc3c3000c0c3033c3ff0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2fff403233c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc333ff38033c0cc3cecf3800e3fcbff20338fce
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30f3ccff33f03cf0f
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 4575185217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03040fd33f7cf03fc3c3000c0c3033c3ff0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc330cccf330f3b3ce003b00ec338033
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 5855185217
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc800ec0cf3f2c3f43f2c30403030c00c103f4ff2
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 16095185217
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff40fd3f07c3d33f40c13fc3ff033c003030c3c30f3c0cc1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0cfccff0ccc03330ccf33cf38cce0f3b00e0fc800ec338fce
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 17375185217
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f4cf000c0c30f0c0ff0
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffcbcf20ff7c3233c83f2
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c146tll c146tlr
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3ff0cc333ff3bcce0f38fce00cfc3f
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 735985237
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f403f2c0307f3cc0030400fdccf33c0cc0cf33000c000c0303030330f3cc
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcf003303fcc000e30fcbc3f2000cf0ff3
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 735985277
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f300ccc330ccf0ce0f3800e3ff43f2c03b3ce
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 732953237
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03300380330fcc0fd03070c1333003030c300cf3330fd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 733113257
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 733273257
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c13333ccc00c0c30f030001
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 733433257
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 733593257
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 734073257
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c13333ccc00c0c30f030001
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 734393257
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 734713257
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf300c800e00cfcf3
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 734873257
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4c0103070c13333ccc00c0c30f033001
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f300cf03300cb0320038cf3
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 735033257
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f300cf03330cbc320038cf3
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 735673257
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf300c800e00cfcf3
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 735993257
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03070c1c0f4cccf330c0c00c0c30f033001
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f30038033c0cccf3
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2012953277
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf00cc00ec038c3303f4ccc0307c3000c0c300330cfd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 3292953277
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c033003b00e30cc0c103f7c3000c0c303330cfd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 4572953277
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40c13330fcc03f7cf03fc3c3000c0c3033c3ff0
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf30cc3333ccc3cecf380ce003b00ec338033
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 5852953277
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf30cf00e00cc3f333f40c103f7c3000c0c30333000e
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 8412953277
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3040fdffc0ccc3f30f30fcc3c3000c0c300cc3cf0
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf00ccc333ccf30ec33b00e3ff400e0c3b3ce
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 12252953277
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3cc330cccf33c33b3ce3ff400ec038033
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14812953277
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc033003b00e30cc0c103f7c3000c0c303330cfd
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 16092953277
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc033003b00e30cc0c103f7c3000c0c303330cfd
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 18652953277
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038cfdf3f400e33300c100c0c30f0c00fd
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30cfc330fcccff
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 21212953277
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd0304ccc3f303c13fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc33300ccc333ccf0ce0f3b00e3ff400e033b3ce
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 22492953277
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f40c13330fcc0f07cf03fc3c3000c0c3033c3ff0
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc33300ccc333ccf0ce0f3b00e3ff400e033b3ce
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 25052953277
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4fcc03040fdf3c3ff000c0c30f0c0ccc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccf330fcf3ce003b00ec338033
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 3292953397
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00380330fcc0c100c0c3033300fd
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 16092953397
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc33f00cc00ec038c3303f40c13307c3000c0c303330cfd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 10972953437
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc00304f03c3fcf030fc0fcc3f3f0000c03030fc0c3fff0
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0c3300fcc33cf000380f0e3c3f40cfd3fff40033
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 4572953457
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f4ffc03040fdffc3cf03fc3c3000c0c3033c0cfc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3cccc330ccc3f3cf3b0ce0f3b00efff400e0338033
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 5852953457
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc307c3d03f7cfc00c0c3033f00c1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcf00f333f3f300cf0330fccff3
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8412953457
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3dfcf4cc133f0ffc0304fc1
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c178tll c178tlr
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cf3300ccc330fcf0ce0c3b30e003bcfd3ff7ffdc03b3ce
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 9692953457
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3fff00ccf3f0f0000c03030fc0c3f3f0
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4033d03cf4ffc100304f0c13cf04f03d
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c179tll c179tlr
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c30cf0cf3c0cf33ccccff3300fcc0033f0f3bcfcef0038f3fd3fff4000ef0338f033
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 10972953457
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3333c30e03f400e00cc0c1f0f4f3000c0c3033f3f3d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 12252953457
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf00cc00e0c383f3fcf40c1f0f4f3000c0c3033f00fd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 16092953457
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc00e00cc3f30307c3d00c0c3033f00fd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 18652953457
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f4cfc00c0c30f0c00c1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f00cfc330fcccff
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 21212953457
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f43c13ff00c1f0f4ff033f0cf000c0c300fc03fc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0ccc3f333fc0ce0f3bffd0ff4ffd0038033
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 22492953457
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff00383fdfff403303f40c1f0f4cfc00c0c303ff3cfd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 23772953457
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00c1f0f4ff000c0c3033c0cfc
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ccc3f333fc3ce0ff7ffd0038033
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 25052953457
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00cfffd00383f303f40c1f0f4cfc00c0c303ff3cfd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 2012953477
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c133040fdf0c00fc00c303030c0cfc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f303c033c038c0ef038c33
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 5852953477
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3040fdc3f7cfc00c0c3033f00c1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff3303f3f300cf0330fccff3
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 10972953477
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0e00cc3f303040fd00c0c3033f000e
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 12252953477
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0e00cc3f303040fd00c0c3033f000e
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14812953477
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f0ffc033003bc0e0fcc0c103f7c3000c0c3033f0cfd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 18652953477
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cfdf3f400e33f00c100c0c30f0c00fd
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cc3f330fccff
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 21212953477
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff400e0f04ffc03040fd03f0cf03fc0f3000c0c3003c0cfc
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0fcc0330ccc03f0f380cef338f0ef03830efc3bfce
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 22492953477
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0e00cc3f303040fd00c0c3033f000e
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 23772953477
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0038ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3330fccc3ff33bfce0c3bf0e0338033
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 25052953477
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ffc0e00cc3f303040fd00c0c3033f000e
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 797769377
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00800e30040c100c0c3000300cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 797769577
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0433c3004f3000c0c300cc003c
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00e0c380c20337002cc0b0c2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 11037793217
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f002003803303040cd00c0c303004002
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 23837793217
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334f010304f3000c0c300cc0c01
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc00ecc080c2c30830e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 797809217
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc38033c30b002cc0800e0304c013c0433000c0c303cc00cd
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 797825217
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc38033c308302cc0800e0334f010304f3000c0c303007002
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 8477833217
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33430cd003043c013f00430c10c0043c303f0c0f030000c03030030c0f001
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33300c3c003303038cc0e0c0cfc3020003bcc02f0008cc0230c08c00e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 11037833217
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04c01f004f3000c0c30f0c3f30
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08002c008ccd0304cc10337ccd
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c205tll c205tlr
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f0ccc00ff03cc33cc38033f03800ec038c0e0c3bc33
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 21277833217
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33430cd0f30400c10c30403c13c0040cf00c004f030000c030303ccc0f301
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c0cc0cce000cc3c3330c38000e3003bc0c23000bc002f330800ce
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 23837833217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc008ccdf334cc1fc040c10337c01fcc0c010cc003030c3c303cc0f01
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc3300ccc330cccccecc380cec0380c2c30800e0c3bcce
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 797849377
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303f70020038c0100c0c3030300c1
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 8477865217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e303803303040fd00c0c303007002
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 9757865217
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00fc00800e30380c103f400100c0c303004002
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 11037865217
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003f0020038c0e03040fd00c0c303004002
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 23837865217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023c040c103f4f3000c0c300cc0c01
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00ccc0e030b0c2003830e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 11037873217
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc00800e00cc0c100c0c3030040fd
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 23837873217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf007f30300433000c0c30f0c0f30
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bcfdc0080fdfc040c13304cfd
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce333830ec30800ec03b30e
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f30cfc330ccfc3f
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 797889377
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x32010000033f6320100009a3f6c7d804631000147d804631a3f747d800011051fbc4400011dd1fbc44000000000018000000019fb18000000db1fb18000011000067d8
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x231000cfb49002317ed8fb4900000000cfdc5002310028fdc5002317ee8fdc504631a3f6cb2900011019fbb29000007ed8fda50001100000b290463100006b2900011db1fbb29
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1677079041) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xa3f78e4600136051fb6628c636dd1fba32046360000653e04636a3f6c53e00004db1fb50e8c63600000a1a0023600000302000040000050e00004019fb50e8c636051fba32
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x11db1f28db00231000ca8db002317ed8a8db00011019f28db000000000a8930000033f6a89300236000cf96e002367ed8f96e000007ef1c4830000063f6a893
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1335149704802) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 41405614961) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xdd1fb051fbdb1fb019fba3f78a3f74000147ee8f0028f7ed8f000cfa3f6c0000600000), (unpackWindows 5 4 5 0x463100231000110000900000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 3) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 3) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 3) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1677079041) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 3) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 3) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 3) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1335149704802) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 3) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 41405614961) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 797905217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c383c2cc0b0c2cf080fd3c040c13cc003030c03303007002
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 8477913217
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3c040c103f4f3000c0c300cc0c01
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c380330fcf3c2c00b302c30800e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 11037913217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03040fd33f4c0100c0c303cc0f01
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c380330fcf3c20c0b302c30800e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 23837913217
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c103f4cfd3cc0c0100c0c300cc0f01
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0c380330fcf3c2cc0b0c20f0800e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 798081217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33300800e03040303007002
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c221M : Machine 4 := unpackMachine4 798569577
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cdc0cbcc1c304cc10334c01f00403c00c0c3030f00c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccf0ce00cf00ec3c800e033b033
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21278593217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3f07fc10f04cc1f3073c10304c01f0040f000c0c30c3c30c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccc03fcccfc330cccf33c0cf0ce00cf00ec0c800e0338c33
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 798609297
noncomputable def c223tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330000303330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c223tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30cf0c33cc0c00c33030c030330c0c30033c00ccc030cc0c
noncomputable def c223tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196620) c223tlll c223tllr
noncomputable def c223tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f301003043301ccc04f3010c0073001ccc30f30cfcc30f001
noncomputable def c223tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0373cc13f307fcc133307ccc10c3040cc1c33043cc1
noncomputable def c223tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c223tlrl c223tlrr
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c223tll c223tlr
noncomputable def c223trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccdff337cccd0f3373ccd033370ccdccc34c0cdf0334cccd
noncomputable def c223trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ef0c38c00e00c3b030e333cbccf2f00c8c0f2f03c8000e
noncomputable def c223trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c223trll c223trlr
noncomputable def c223trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c333f0cccc33f30cc3c33cc0cc0c33c00ccc0330c0cf0c33
noncomputable def c223trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f300ccf0333003cfc0f3
noncomputable def c223trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c223trrl c223trrr
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlll.values = true := by
  decide +kernel
theorem c223tllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllr.values = true := by
  decide +kernel
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196620) c223tlll c223tllr (by decide +kernel) c223tlll_closed c223tllr_closed
theorem c223tlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrl.values = true := by
  decide +kernel
theorem c223tlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrr.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c223tlrl c223tlrr (by decide +kernel) c223tlrl_closed c223tlrr_closed
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trll.values = true := by
  decide +kernel
theorem c223trlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlr.values = true := by
  decide +kernel
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c223trll c223trlr (by decide +kernel) c223trll_closed c223trlr_closed
theorem c223trrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrl.values = true := by
  decide +kernel
theorem c223trrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrr.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c223trrl c223trrr (by decide +kernel) c223trrl_closed c223trrr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 798609377
noncomputable def c224tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x4dc5c355560844013717455558211004dc5c000360844013717003558211004dc5d8455608440000000d84600c0004dc5c3611808340000000000000c0004dc1c0000003000000004603580c0004dc5d561180834
noncomputable def c224tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x4d370f555555558134dc3d8455555604d370f0d5555558134dc3d1555555604d370f0d8455558134dc3d561155560000000558460793134dc3c00000d5604d370f0000d5558134dc3c00d555560
noncomputable def c224tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 21891093257128004) c224tlll c224tllr
noncomputable def c224tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x134dc3d1558455804d370f555611560000001d561180d784d370f003611560134dc3c3558455800004d345555845c000134d5555611700004d300355845c000134d8455611700004d30d555845c000001c361180d78
noncomputable def c224tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x134dc0d845560f400004c361181c2900001355846070a404d37000035583d00000061180d607400004c000001c2900000080d603100400000184600c4010004dc000003607400004d180d61c29
noncomputable def c224tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50177) c224tlrl c224tlrr
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5222683775344) c224tll c224tlr
noncomputable def c224trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x134c00d821c690004d30d560871a400004c35584604d000013455611813400004d55584604d0134dc45555560f404d37155555583d0134dc00355560f404d37184555583d0134dc0d555560f400000000d84604d
noncomputable def c224trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x134dc0035583c88000010361180a0e000004558460283804d370000360f2200000061181e1c08000010000000a0e0004d355560871a400134d846021c690004dc0000001c08000011180d60a0e
noncomputable def c224trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 339548664110185) c224trll c224trlr
noncomputable def c224trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x4dc6118086978001370355821a5e0004dc4556086978001371555821a5e0134dc0d84603c8804d371561180f220134dc0d55583c8804d371155560f220134dc5555583c8800137000d821a5e
noncomputable def c224trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x1346021a4dcc0000018460293130000130d821a4dcc00004d5608693730004dc5556115e080000000000293130004dc0036115e080013703558457820004dc4556115e08000002035829313
noncomputable def c224trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 342052370077538) c224trrl c224trrr
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 21734150588731170) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 21734138169350205) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 4 6 0x5584600d84605555584555580d55586115580035584603580000d85555554555550d55556115550035555584550d84550000d55556114556110d561100361161180d6118085556084556080d5608003608000003000000), (unpackWindows 5 4 6 0x134dc0004dc0004d3000013000000), c224t⟩
theorem c224tlll_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlll.values = true := by
  decide +kernel
theorem c224tllr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tllr.values = true := by
  decide +kernel
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 21891093257128004) c224tlll c224tllr (by decide +kernel) c224tlll_closed c224tllr_closed
theorem c224tlrl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlrl.values = true := by
  decide +kernel
theorem c224tlrr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlrr.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50177) c224tlrl c224tlrr (by decide +kernel) c224tlrl_closed c224tlrr_closed
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5222683775344) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trll_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trll.values = true := by
  decide +kernel
theorem c224trlr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trlr.values = true := by
  decide +kernel
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 339548664110185) c224trll c224trlr (by decide +kernel) c224trll_closed c224trlr_closed
theorem c224trrl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trrl.values = true := by
  decide +kernel
theorem c224trrr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trrr.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 342052370077538) c224trrl c224trrr (by decide +kernel) c224trrl_closed c224trrr_closed
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 21734150588731170) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 3) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 21734138169350205) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 798609477
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f33330cc0f00330000c33030fc0c03330
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400c1033043001cccf0f33cfccf03301
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c225tll c225tlr
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc030e000cffcf2333c8fcf200038f0f2fc0c8c0f2300cbf0cd03334cccd3c0cbf0f2
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 798609497
noncomputable def c226tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0f330fccc03330000c3303000cc33330
noncomputable def c226tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf3fc3c00cf33c3c3c0f3f03c0f0f0fc3c
noncomputable def c226tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c226tlll c226tllr
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc37f00d3cc37fcc1fc3040cc13c037f301fc0043301fccf0333ccccf0f33c0c00400c1
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c226tll c226tlr
noncomputable def c226trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3373ccd3f337cccdf03340ccd333343ccd
noncomputable def c226trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc38000ef0038ccf2f00c8c0f2f03cbccf2
noncomputable def c226trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c226trll c226trlr
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cff0f3cc3ccf0f30f3cff333ff0ccf333030cc00333c0cff0333f0cc30f3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c226t⟩
theorem c226tlll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlll.values = true := by
  decide +kernel
theorem c226tllr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tllr.values = true := by
  decide +kernel
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c226tlll c226tllr (by decide +kernel) c226tlll_closed c226tllr_closed
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trll.values = true := by
  decide +kernel
theorem c226trlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trlr.values = true := by
  decide +kernel
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c226trll c226trlr (by decide +kernel) c226trll_closed c226trlr_closed
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 798617297
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cc0f203370cdc0cb0f2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 798617377
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073013c07f013007c0100c0c303030301
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c3c800ec33703203cb00e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 798617477
noncomputable def c229tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ead9969b0aa6a01da6c22ea80769b0aa6b665a6c2a9a800048c00000000602a9380001808e0e00006022ea800048c
noncomputable def c229tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806a9ada764cc8bab69d9332a9ad9964cc8bab69da6c2a9a80764cc8baa01d93322ead9964cc
noncomputable def c229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927786158512) c229tlll c229tllr
noncomputable def c229tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x88000c298bab6659896a9ada766258bab69d98962ea80766257552000ec7411c0003b1daa6a01d9896a9ad996625
noncomputable def c229tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d533b32d55d54b2ccb55045ccb32d541170eccb55002369d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2375640889) c229tlrl c229tlrr
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869149) c229tll c229tlr
noncomputable def c229trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ced3b557552cb4ed5411732d3b554d533b4ed541170ed3b55045d3b32d553548ed3b5575523b4ed55354b2d3b55
noncomputable def c229trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45c000eb693548003ada7552000eb6811c0000382002201d9d85354800038275520000e08002000050e
noncomputable def c229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74976148309) c229trll c229trlr
noncomputable def c229trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548ed3ada4d533b32b69d54ceccada045d3b32b69d54b2ccada75523b32b681170eccada4d52cb32b6811732ccada
noncomputable def c229trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a24dd54ced3ada045d3b4eb6811732d3ada045c3b4eb69354b2d3ada7552cb4eb69354ced3ada
noncomputable def c229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563168474) c229trrl c229trrr
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372442) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 8 3 5 0x4711756a9a8011045ceaa53548000), c229t⟩
theorem c229tlll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlll.values = true := by
  decide +kernel
theorem c229tllr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tllr.values = true := by
  decide +kernel
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927786158512) c229tlll c229tllr (by decide +kernel) c229tlll_closed c229tllr_closed
theorem c229tlrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrl.values = true := by
  decide +kernel
theorem c229tlrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrr.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2375640889) c229tlrl c229tlrr (by decide +kernel) c229tlrl_closed c229tlrr_closed
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869149) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trll.values = true := by
  decide +kernel
theorem c229trlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trlr.values = true := by
  decide +kernel
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74976148309) c229trll c229trlr (by decide +kernel) c229trll_closed c229trlr_closed
theorem c229trrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrl.values = true := by
  decide +kernel
theorem c229trrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrr.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563168474) c229trrl c229trrr (by decide +kernel) c229trrl_closed c229trrr_closed
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372442) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 798617497
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013007c0100c0c3030f0301
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330038033c0cc0f203370cdc0cb0f2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 798617577
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdf3040cdc307f010304cc1cc07c010c04c3c00c0c303004f01
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cc0cec33800e03cb0f2c03b033
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 798625237
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaaa01df5372aa8000e31002a01df53799500037290578000f47555e0003d1d002a00038c55598003be88f32000d5701598003be8e65400014300000000180af0e00006032a500001804f32000d5700000003201
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe6540032aed3ccdf5e8ab8f337d7a2ac0005f5e483002a01ea7cb2aa807a9f200000032a4c09e0077cea00003bebd5b9950efaf560008000183b9988efae7905780000e0955e0000382ca9c000183b31e0077cea
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1223667321) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1df401dc0018000), (unpackWindows 12 3 5 0x55780af331e013c8f329e672aa8015e663cca80048000), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1223667321) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 798625257
noncomputable def c233tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1555e6400000ca5c5557990000d72970955e64000000a5c5557990000002970025e6400000ca5c25e6510000005cc15799440000017300000000000000c0192841c0000003000157870000000c0157994400000d730
noncomputable def c233tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x97990000176915e64a1000000da1d00055e0000036874000054000001e390000000000031004979928000000c0d0005530000035da157994400035d76855e64a0000001005579928000000c0d
noncomputable def c233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2190056463349634920) c233tlll c233tllr
noncomputable def c233tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x95550005da79c400005400035da4d55e64a0000033174000954001769e712557990035d76915555e6400d75da455557990000176914955e6400035da455557990000d7691557992800035da4d
noncomputable def c233tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55e0000001c0955555435d769e710000090035da7a05e64a100000007025555550035da79c402555435d769e715555550005da79c402555400d769e712555550035da79c495555435d769e71
noncomputable def c233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 672537452752576113) c233tlrl c233tlrr
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 672696881914436165) c233tll c233tlr
noncomputable def c233trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25e0005da7198955e6400d76912a5557990035da44a800000000d76a05655579900000c44a8955e6400033112a55e64a0000da4c48025e6400003112a25579900000c44a9555e6400033112a
noncomputable def c233trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25555e00001765a895557835d769c6655555e0d75da719802557800005d96a25555e0035da719955557800d769c6625555e0005da7199555578001769c6600955e0035da719802557835d769c66
noncomputable def c233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10510781430275174) c233trll c233trlr
noncomputable def c233trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25501769c55ec00000035da8090300000000000e544c00002405da7157b25555e0035d765a955557800d75d96a00025e0000d765a895557800035d96a55555e0000d765a800005400036937a
noncomputable def c233trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x5555555d769c55ec00095575da7157b0095555d769c55ec95555575da7157b0095550d769c55ec95555435da7157b25555501769c55ed55555405da7157b0002550d769c55ed55555435da7157b
noncomputable def c233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10508309075793275) c233trrl c233trrr
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1537231055084706154) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1099511631374) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 6 0xd75da0035da0005da0035d70000d7000017000003000000), (unpackWindows 17 4 6 0x55555e25555e00955e00055e00025e55579925579900979955555525555500955500025500001555e64a000009799284000000), c233t⟩
theorem c233tlll_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlll.values = true := by
  decide +kernel
theorem c233tllr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tllr.values = true := by
  decide +kernel
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2190056463349634920) c233tlll c233tllr (by decide +kernel) c233tlll_closed c233tllr_closed
theorem c233tlrl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlrl.values = true := by
  decide +kernel
theorem c233tlrr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlrr.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 672537452752576113) c233tlrl c233tlrr (by decide +kernel) c233tlrl_closed c233tlrr_closed
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 672696881914436165) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trll_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trll.values = true := by
  decide +kernel
theorem c233trlr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trlr.values = true := by
  decide +kernel
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10510781430275174) c233trll c233trlr (by decide +kernel) c233trll_closed c233trlr_closed
theorem c233trrl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trrl.values = true := by
  decide +kernel
theorem c233trrr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trrr.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10508309075793275) c233trrl c233trrr (by decide +kernel) c233trrl_closed c233trrr_closed
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1537231055084706154) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 3) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1099511631374) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 798625337
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f03f3c033f00f3c330f03c3c33cf0cfcc33c30cccc33030000c030300f0c030f0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcccf33333cccfc33330c33c3330cccf033300c33030fff00ffc33ff030030c30c
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc320ff34c03203f34c3cd0cf34cfcd3333400cd303343f010f00433010030403cd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3303038cff2000380f0e333c83f32303c80f3230cc8333233cc8c3f2
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 798625357
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03f3c333f03c3c0ff30cc3c33cf03ccc0fc30cccc0f030000c33030cf0c33f30
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0400c10f0073fcc0c0043301cf3333f0ccc3333c0c3ffc3300cccc3333cc
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8cc320ff3433cd33f34c0320f33430cd33334cf0d33034c30d30334c3cd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3300c38000e030380f0e30fc8c0f2333c8cf3230cc833320fcc8cff2
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 798625537
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0043f01ccff0cffccfff03ff0cc3f0f0f0000c330300cfc0c3fc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3333fc8000e03c38333203cc80fcd3033433cd300c8c3f2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 798625557
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304c0cdcfff030010fc04fff0cc3f0f0f0000c330303cfc333fc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3333fc8000e03c3833320fcc83fcd0cf34cfcd300c8c3f2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 798633217
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdf0040c100c0c3030070c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33003b00e00cfc33
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 798649377
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cf00ec0c800e00cc0fd03070c1300403030c0c0cf0070fd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 798649577
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f70323307cc103f7c010304c3c00c0c3030070c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033c0380cec338c33
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 8478665217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00fcc038000e0c0380033303f400c1003f73030000c030300c004c032
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 25118665217
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b72000e3540068000929035a002b2f4000000320100000000601b2380001806e6a00006000d9000389d
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x272f7eb4f9b98800050e6b720002aa8002000050e0013ad3f374004bdf7cdd03640000e09b28800050e
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1274346717) c242tll c242tlr
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x13ad69f9c004bdfa7e70012fd69f9c006814f6cb03640029f1dadc800a7c7035a053df9c006a9efbb70000fd3ee9c0006b4fba70000fbdd20c09ceb5ad3e0272a7bf57800069f748300000029a4c0003df7bb7
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42076581182) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x35ad3f5a7bf4f7df5a7bf4f53de053c0050000), (unpackWindows 6 3 5 0x1adc81b2035a00340048000), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1274346717) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42076581182) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 23838673217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c800ef3040fdc3f40c1c304c0100c0c30f004cc1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3330fc333ccccf33c0ccc33033b0ce00cfc33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 25118673217
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38033fff7cfd3ff7032c3f70c103f4c0100c0c300304cfd
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 798697217
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc103f73c1f3043c13f040c1c304c0100c0c30f004cc1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccf0ce00cf00ec0c800e033b033
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 798705237
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd30040c1c304ccc00c0c30c033ccc
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00ccff2c0c83f2cfcbff2
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 798705257
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4c0103070c13333ccc00c0c30f033001
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccff2ffc800ef3c83f200cb03233cb3f2
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 798705277
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf330c0100c0c303333c01
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33ffc800e0fcb3f23fcb00e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 798705337
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff30fccc3cf303f0c03030330c3c33333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33000380c0e0cfc8c33233cc83ff2300c8c3fd33ff4c0fd0f00400c1333f4cc32
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 798705537
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcfcff00ffc0fff3f0fc0cff00ff0000c330303c3f0f3fc
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff04c0fd03f043fc13ff0433c13cf04f0c1fc00400c1fc307f3c1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3ce3033bc0ce00f3bf3f20003833f2300cbc0323cfcbc00e
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff33fcccc0f330fccff0330cccc003333f3bcfce3c0ccf333
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 4638713217
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33800ec03bcfdc3f4cfdc0cbcc1c304cc1f00403030c0c0103040fd
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3ff33ccccf33f0cc033c0ccc330ccc3f3
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5918713217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032003b0fd33f7cfd03070c100c0c3030040fd
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00fc0cc3f3cfcc0cf
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 18718713217
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cfcfdc3f4cfdc0c80c1c304c0100c0c30f0040fd
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22558713217
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1f0040c100c0c3030070c1
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdff040fdc3f43fd
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf03330cfc330f3b3cec0380cec338033
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff33ccff330fcfff3
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 799369377
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333000cc303300ccc033c0f3f0000c030f03c3c0fff0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3430c10f30403c13cc04ff0133f3030013c00400c1
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcbc0f2f33cbc3f200cc833320ff34c032f00c83f32
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333000cc30330f0cc00ce30038c30e33c380cce
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 799409217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830ec3cb032cccb3f20304c013c04cf000c03303fc03cd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 799425217
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f013ffc030013c0040cf0000c030f03c3c03ff0
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f3403c10030430c10f30403cd
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003bcff20003bc3f2f00c80f3230fc8cff2
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc003333c3800ce033383033
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 11039433217
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304c01f004f01f3c0ff000c00f033c3ff0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3cbfcd00cb032ff043cdf3043c13f04fcd
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce00cc0cec3383cef03830e003b00e303b30e
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c259M : Machine 4 := unpackMachine4 23839433217
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04c01f004f010fc0ff000c0cf0f3c3ff0
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8fcdff370323f07fc13307cc10f043cd
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338ccec03830ec3cb3f2003b30e
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333cf3803330ccf33
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 799449377
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c3b0f2c0cb332cfc80c13004f01333003033c0ff03f303fd
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 8479465217
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80c10ff4c0100c0cf03fc0f01
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfce00cc30ec3cb3f20038cce
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 11039465217
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc1f004f01fc04ff0ffc0cf000c00f0f3c0c01
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800ec0cb332c3c8ffdfff7fc10f04fc10ff4032
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcef3383cecf380cec33830e303bc0ecc38cce
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 23839465217
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304c01f004f010fc0ff000c0cf0f3c3ff0
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffdc0cb332ff043fdf3043c13f04ffd
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf3b0ce333bcce0c3b30ecfc800ec0380ce
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 11039473217
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c033333c00ec3cb3f20c3b03203043fd300403033c0ff03c07332
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 23839473217
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc1f004f01fc04ff0ffc3cf000c0cf00fc0c01
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb032ccc80f20ff4ffd0f04fc1ff07ffd
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff380330f3b3ce3f3b0ce333b30ec03830e033bcce
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfffccc33ff0cc3333cccf3f
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2079505217
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c010fc33f03004cf000c00f0c3c3cf0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4fc13307cc10f07fc1
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f380ce0fc800ec03b0ce
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cf3330cfc330ccff33
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c320M : Machine 4 := unpackMachine4 862609397
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380333cc8fcd30c800e0307ff00c33f3000c3c30f3c0ccd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 862609477
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c800ef0cbccd30c8cf20304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 862617377
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3013f300013c33ff03030cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330fc8f3203c800e30c8fcd00c8ccd0c340cd0f34332
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 862625217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00ccf323f34c32003bff00307f3000c3c30f3c0ccd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 3422633217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00e00ccccd00c3c300304c32
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 5982633217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc0e00cc0f33334c3200c3c30030400e
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 8542633217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0038c323cc830e3337ff00307f3000c3c30f3c0fcd
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 12382633217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0038c323cc830e3337ff00307f3000c3c30f3c0fcd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16222633217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf334cc100c3c300307cc1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc33003b00e00cfc33
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18782633217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e30cbc320038ccd00c3c300307ccd
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 22622633217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33f0038c323cc830e3337ff00307f3000c3c30f3c0fcd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 25182633217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304ccd3f37cf000c3c30fcc3ff0
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcf0e0038c0e0c38033
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 862705237
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd0c0c800c1f030430fdf0030f0cc000c300303c0c3f0cc
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0033f00cc0f33c003803ce0cfcbf3f20003bc3ce
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 862705257
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000730cc3c333f0cc3c033f00c000c030303c0c030cc
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30320c3f730fdc00c800fdc0304c03df00f700fd
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3833f2ccfcbf3f200fcb03f2cc3c8f0f2fc3cbc3f2
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff33c3ccfcf333fccf0033c0f3bc3ce000cc0f33
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 862705337
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc00e0c383ce3cc8cf233f4ffd30c8ff2
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 862705357
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc30e03383ce33c8ff23ff4c323cc800e
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 862705537
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00ccff233f4c3233c800e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 862705557
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f380333fc8c3233c800e33f7ffc0307c3c00c3c30f3f0ffd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 3422713217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf33380330fcccfd30c80c100c3c3003f400e
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 5982713217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c30030400e
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 8542713217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c380333cc8ffd30c800e0307cf0ffc033000c3c30fcc0cfd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 11102713217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40c13fc3ff003f7f3033c3c3000c0c303cc3cf0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf3f380330fcc00e0c3833200c8c323cc8cce
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 16222713217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e00cccfd00c3c300304c32
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 18782713217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc00e30cbc3233f4030f0c00c1f3f4033
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 863425437
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c38c323334fcd3cc80fc30f0f3cf3c0030f0c3f30ffc00c1
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1181009437
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e0f340c103340c200f0cf03fc033000c0c303cc033c
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1181017437
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1181025437
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff000f033c03c0cf000c0c303cc03f0
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0ce0f38033030800e03343cd0c0830e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1181033437
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330c3803303080cd0f3400e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1181057437
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c130f703c00c0c3000f3c01
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccc2c0080c2c30bcc2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1181089437
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0cf000c0c303cc03f0
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00cc00e03f43fd030830e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1181097437
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100f033c0304cf000c0c303cc0ff0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00cc30e0ff40c200380ce
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 1180961457
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccc2030b0c200380c1c30703c00c003c3007002
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 1180961477
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008f0233040c1c304fc10cf003cc0f333000c3030c3c333c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf3330cc033c0cc333033830ecc3800ec308cc2c03b0ce
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1180961497
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf330cc3ce00cc3330c380c2003833c00c003c03040ce
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1181209237
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0300f0c3c0cf00cc333000c303030c0f30
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc103070c1cc30f0c3330cc1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380c2c308cc2c3f43fd0cf733d03f73fd
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3380330c3b30e033b033
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1181233217
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf330cc3ce00cc3330c380c2003803d00c00c10cf40ce
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15261489217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00cc03f00383cd030830e0304cf03fc033000c0c303cc00cd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 15261497217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 15261513217
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f0c380c200380330334ff00304f3000c0c3033c03cd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15261569217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00c10f04cf000c0c303cc03f0
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc0ce030800e0c383ce
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15261577217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c103f4cf000c0c303cc0ff0
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc3ce003830e0338033
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1182561237
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80c13304fc1c3c0c0c00c3030ccc0f0c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc0cec03830ecc3b0ce
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 1182585257
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c307c0c00c0c303033001
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf200c80f2c3cbcf2
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1182617257
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01f03300100c0c303030301
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2003803303cb0f203370cd00c8cf2
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 1182625257
noncomputable def c365tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x74514405da7205445145101769c815000074405da7205481e6510000035cc000001c00003a05400745101769c815000001c35da720240000075d769c8090781e1c0000003000000000000000c0192841c00000030000000701769c8092079944000001730
noncomputable def c365tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x781e6400035ca5c4607990000d72970781e6400000ca5c1e07990000002971181e64000000a5c460799000003297001d14575da720541d14515d769c815114514435da720540074510d769c815074514435da720540001d15d769c815114514575da72054
noncomputable def c365tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127832682864724) c365tlll c365tllr
noncomputable def c365tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x781e6400035da454607990000d76914781e6400005da4500781e0000036874000780000001e39460799000017691400000000000c40181e64a000000303607994400035d7680078130000035da000074400035d76881e64a0000001005e64a1000000da1d
noncomputable def c365tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x74518000d769e714514600035da79c400078000d769e711d14600005da79c5145180001769e710074600035da79c607992800000cc5d0001e00005da79c607992800035da4d1e07990035d76915181e6400d75da450001e00000d7693401d180001769e71
noncomputable def c365tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924371176005) c365tlrl c365tlrr
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2190056463349634920) c365tll c365tlr
noncomputable def c365trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1181e6400003112a1e07990000cc44a800000035d769c1e000004000000383a0799280003693121e079900000c44a801e0780000007020000005da7091c0914518035d769e710074600d75da79c474518035d769e717992840000001c08000000000e54702
noncomputable def c365trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1e07800005d96a1d181e00001765a874607835d769c6645181e0035da719801e07835d769c6645181e0d75da7199146078001769c6600781e0035da719801e078001769c661e07990035da44a9181e6400d76912a1d181e0005da719874607800d769c66
noncomputable def c365trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1261542533196091690) c365trll c365trlr
noncomputable def c365trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1145145769c551820000070035da460801d145769c551820000075da7154608000745769c551821d14515da715460874607800d75d96a45181e0035d765a914607800035d96a00781e0000d765a874607800035d96a00781e0035d765a800078000036937a
noncomputable def c365trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x74518175da7157b4514605d769c55ec00078175da7157b1d14600d769c55ed14518035da7157b0074605d769c55ed14518005da7157b0001e00d769c55ec01d18005da7157b00000000000e544c00078005da7157b1d146001769c55ec01d18035da7157b
noncomputable def c365trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 100355475715) c365trrl c365trrr
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1244690593352112490) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 131955848289905) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x5d769c0d769c01769c0d75da0035da0005da0035d70000d700001700000e000003000000), (unpackWindows 17 4 6 0x4514601d14600074600001e045181e1d181e00781e4607991e07994514511d14510074510001d181e64a000007799284000000), c365t⟩
theorem c365tlll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlll.values = true := by
  decide +kernel
theorem c365tllr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tllr.values = true := by
  decide +kernel
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127832682864724) c365tlll c365tllr (by decide +kernel) c365tlll_closed c365tllr_closed
theorem c365tlrl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlrl.values = true := by
  decide +kernel
theorem c365tlrr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlrr.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924371176005) c365tlrl c365tlrr (by decide +kernel) c365tlrl_closed c365tlrr_closed
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2190056463349634920) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trll.values = true := by
  decide +kernel
theorem c365trlr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trlr.values = true := by
  decide +kernel
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1261542533196091690) c365trll c365trlr (by decide +kernel) c365trll_closed c365trlr_closed
theorem c365trrl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trrl.values = true := by
  decide +kernel
theorem c365trrr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trrr.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 100355475715) c365trrl c365trrr (by decide +kernel) c365trrl_closed c365trrr_closed
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1244690593352112490) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 3) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 131955848289905) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1182633257
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c30004330cccc30f30ccc030f00c000c030300c033f00c
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb0032003cb00f2f030400cd0030700c13030700cd
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245761) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf23f3c8ccf2f33c83cf2fc3c80cf20c3cb30f23c3cb0cf2
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccc0333c0cccc333c00ccc0330003b000e000cfc033
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245761) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1182697257
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30007c001ccc30f30cfcc30f00cfc030300c000c03030cc030330c
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cb00f2003f700fdc00cb03c130f07c0c1c0304c0c100f07c3c1
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c8fcf2333cbccf20f3cbf0f2033cb30f2f03c830f23c3cb0cf2
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccfc333f00cc0333c0ccc0033c00cc00ce0003b000ec0338c033
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1182705257
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03070c1c0f4cccf330c0c00c0c30f033001
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccff2ffc800ef3c83f203cb0f233cb3f2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 1182585277
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc00e00cccf203cb0f2f3cb0cdc3040cdf03003030c0c0c0307032
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1182609277
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33043c0c003073ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3303c3800330303800f200038030e30cc8c032330c8c3cd03334cccd33f34cf32
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1182617277
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1f03030100c0c303033301
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c800e00cf0f2c33703203c8cf2
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 1182625277
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304c0cd0c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c330303800f2000380f0e33cc8cc320ccc83fcd0cf34cfcd300c83f32
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1182633277
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c800c130334c032cc030330c000c330300c033330c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333000cc03330cccc0cce033c8ccf200038ccce
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1182689277
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf033300c0f0333ff003fc03ff00c03033f0cc3c33cf0cccc00030cc0c33c30cfcc333f0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c8cffd300c8c3fd303f4ccfd03ff400c1ccf333fcccc333330c0fc333f0ccf3300fc1
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333800ce30338c30e03038cc0e33c38000e30fc8cff2033c8cf32003c8c0f2333c8c00e
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3303ccc3f330cccf3c3300ccf3333cc0cc00330c0cc0fce00f38c3ce33f383c33
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1182697277
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd300c800c10cf0733c1cc030330c000c330300c033330c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333cccccccce000cc033300038c0ce303c80cf2333c80cce
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1182713277
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330cccc303c0c0c033300ccf03333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f233cc800f2330c8cffd300c8c332333f400c1303f733cccc3333ccccff30c3fd
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfce33338c3ce30338cf0e003380cce33038c00e03038cff2333c8c3f200038c30e
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3ccfcc3ff3cfccc0f330fccc33f30cccf3c3300ccf3033000cc30330f0cf3333
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1182585437
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80c13334fcdf3c0c3c00c3c30fcc0f3c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc0cec03830ecc3b0ce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1182609437
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c800e0c383cd3cf00c13334fcd
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1182625437
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3803303c8ccd3f3400e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1182689437
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c800e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1182697437
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130f0f3c0307cf000c3c30fcc3ff0
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00cc00e0ff4ffd03c830e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1182705437
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3ce00cc00e3ff40f20c380c130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1182585457
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c307c3c00c0c3030f3c01
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf2c0c80f2c3cbcf2
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1182617457
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01f0f3c0100c0c3030f0301
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2003803303cb0f203370cdc0c8cf2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1182689457
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x380033f00c833fd0fff400f2003040ffc3c004f3f0000c330300c0f3c0fd
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1182609477
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf200380f2f337c3233c80c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1182617477
noncomputable def c387tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab665a6c00ea80769b0012b665a6c2a9ad9969b0aa6a000123004a80769b000000000602a9380001803ef20000602a9a80769b0
noncomputable def c387tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc8040ead9964ccaa6b69d93300eada764ccaa6a01d93300ea80764ccaa6b69da6c00eada769b0000e002b712a9ad9964cc
noncomputable def c387tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20093299120) c387tlll c387tllr
noncomputable def c387tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab69d9896a9ad99662503ab6659896a9ada7662500003b32c76a9a8076625000169d9c453548003b1d7552000ec740ea8076625
noncomputable def c387tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ceccb557552cb32d5400732ccb554d533b32d540070eccb55000169d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c387tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c387tlrl c387tlrr
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93938177) c387tll c387tlr
noncomputable def c387trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d533b4ed55d54b2d3b55001ccb4ed540024ed3b55001c3b4ed5400232d3b5500083b4ed553548ed3b5575523b4ed55354b2d3b55
noncomputable def c387trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83b32b6807d8000caa4d52000eb69d548003ada4d520000e080000151382001d3b4ed5407d8003b65000e01d99b4002000050e
noncomputable def c387trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630277461) c387trll c387trlr
noncomputable def c387trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d3b32b680024eccada4d533b32b69d54ceccada4d52cb32b69d54b2ccada75523b32b680070eccada0008cb32b6800732ccada
noncomputable def c387trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8934d533b4eb69d54ced3ada001d3b4eb69d54b2d3ada75523b4eb680070ed3ada4d52cb4eb6800732d3ada
noncomputable def c387trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368401114) c387trrl c387trrr
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372442) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961675605) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed665803b4ed365a63b4e76632cc1d9800280018000), (unpackWindows 9 3 5 0xfb03ab54d40073aa94d52001c0020000), c387t⟩
theorem c387tlll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlll.values = true := by
  decide +kernel
theorem c387tllr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tllr.values = true := by
  decide +kernel
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20093299120) c387tlll c387tllr (by decide +kernel) c387tlll_closed c387tllr_closed
theorem c387tlrl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlrl.values = true := by
  decide +kernel
theorem c387tlrr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlrr.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c387tlrl c387tlrr (by decide +kernel) c387tlrl_closed c387tlrr_closed
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93938177) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trll.values = true := by
  decide +kernel
theorem c387trlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trlr.values = true := by
  decide +kernel
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630277461) c387trll c387trlr (by decide +kernel) c387trll_closed c387trlr_closed
theorem c387trrl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trrl.values = true := by
  decide +kernel
theorem c387trrr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trrr.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368401114) c387trrl c387trrr (by decide +kernel) c387trrl_closed c387trrr_closed
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372442) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961675605) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 3742561497
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3338033f0cc0f200c0c3c030400e
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 5022561497
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3338033f0cc0f200c0c3c030400e
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 8862561497
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccfce00cff330c380f20038f3c00c0c3c0304cce
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 16542561497
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc380ce003b00e0c38cc13f04f3c00c0c3c03040f2
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc33f3ccff33f3ccc33f0ccfce333b3ce00cc333
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 17822561497
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f00ccccef33bc33f3c80f233cbc3c00c0c3c030400e
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21662561497
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3380f2003830e3cf00c100c00f030f03c1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcfc330f38fce00cc333
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 22942561497
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3cfff3f0ccfce00cff330c380f20038f3c00c0c3c0304cce
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 10142561597
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0c100c0c3c0c040f2
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1182729217
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fc13034f0dc3c00c100c3030ccc0cc1
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc0cec03830ecc3b0ce
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1182809337
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00ccc3d33f40f23033c0c00c3c3000300c1
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1182809537
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3330c380ce0f38ffd03c8f3d0f04c3d33f400e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2462833217
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38f3d03c800e03043c100c00f00fc0c3d
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff33f3cfff300cfc3333383ce3f38333
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 8862833217
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccfce00cff330c380f20038c3d00c00c13cf4cce
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 21662833217
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3380f2003830e0f04c3d00c00f00304f3d
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcfc330f38fce00cc333
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1182849357
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f200380c100c00cc0c04c3d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1182849377
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc03330cf30ec03830e03380f23cf4332330403003300c130f400e
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1182849437
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f20038cfdfff00c130f7cfd
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 2463041217
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038fc103c800ec3c00c100c3030ccc0cc1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0cccf33303c033cc380cec338c33
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 3743041217
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2303cbc0c1c00c800f20030700c1000c0c001f0004c0c1
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c8ccf2f33c83cf2fc3c80cf20c3cb30f23c3cb0cf2
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303300ccf0033300cfc0330033b00ceff3c8000ec00380033
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fcc03cf00f30ccfc3330c03ff00f
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 8863041457
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c80cf2300cb33010030400f2cc004cc3c0c004c03c000c0003c030f03301
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0cccf3333cc03c0033cc0cc0cce00038c0ce333380333
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 8863041477
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce03c800e0c38c3200c003c0304f32
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3fcf300cfc33fccfff3
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 15263057217
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d3033400c1c0307000dfc3c00001000c0f0303c3c30001
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2f03c80032003cb00f2ccf34f3cd0c33730cd0cf37f3cd
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ce000cffcf20003800ce0f3cb3cf2c33c8ccf2f33c8fcf2
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccff303f0ccff333f30ccfc3330c0cc0333c0ccc303f
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 15263065217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038fcd03c800ef3c00c100c3c30fcc0ccd
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccf3330fc033cc380cec338c33
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 15263097217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83320c34ccd3f37ff00007f3000c3c30f3c00c1
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3ccccf33fcc03330cc0ce003830e0f38333
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 15263105217
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c380f200380333337ff00307f3000c3c30f3c0fcd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 15263113217
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfc30e3f340f20038033
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c414M : Machine 4 := unpackMachine4 15263137217
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x786150f5e14d0001d43d7853401e150f5e14d8612c02546cf400000000c4011e12c02546cf6184b00071b3d8614c070f5d0218532543d7401e14c070f5d0001d32543d7400000000000c0001df000017301e14c950f5d00784b00000401
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x84b1000001c08b6d80000070284b6c000061c4786101c3cb5d86184070f2d7400070005e17d1e184950f2d7401e100000b5d00784950f2d76186170f5e14d00785c3d78534786170f5e14d84b6c0009614618612543cb5d
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 589756202606925) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6d81c0000240c000000030f138612c070f41ba184b2543d06e1e12c070f41b8b1070000090386184950f40b801e12543d02e1e184950f40b8b6d80002541e000100000303a12c40002541e2db6000007098784b2543d06e
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1e18543d04e1e186150f413870001d43d04e1e12db00950f6384b6c001c3d8c01e150f4138786185c3d04cbc01e170f4132f1e185c3d04cbc786150f4132f8612c02543c4c01e150f4132f8618543d04cbc000700031f3f
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132263527649043) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 12830466) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1c00950070f2543c000c000240000), (unpackWindows 10 3 6 0x8618478610078612db2db62184b1e12c000784b100000), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 589756202606925) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132263527649043) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 12830466) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 15263177217
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f7cf000c3c30fcc3ff0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00cc33330fc0ce03c800e0c383ce
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 15263185217
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fc3ce003830e00ccffd0304cfdf3c0030f0c3f30ffc00f2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 16543041217
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf79000038201eeea36584008d28d96101ef4a36584008a5cd96100000000600000000320101ee00024a4008ba8d961
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3de4ea528d8f7925d4a360464ea528d8119012ea3600000534e08002000050e3de40025c7811925d4a36
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57709442) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39b889fbc8e000120c00051b848300000029a4c003a5cdc5e3de54a528d80003a8dc4600014a37118003d28dc5e
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ef4a51b2c07bba946cb00234a51b2c008a5d46cb000f46e2e9c003800abb701ee04b9b2c008ba946cb
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85690527) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75516955190) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x146e294a3a944ba804ba946ba8d4b9a00280048000), (unpackWindows 5 3 5 0xf73de400440038000), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57709442) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85690527) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75516955190) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116
