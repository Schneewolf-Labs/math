import SchneewolfMath.BusyBeaver.BB4Partition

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
