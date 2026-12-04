import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c0M : Machine 4 := unpackMachine4 79871257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c000e0000c00cd000c003cc003c403f2
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 102271257
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03f2000f800f1000c0303000f3000cd
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 105471257
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc403ccc0f30c3cc0033300cc000c0000c30030c0cc
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c03400cdc0334000d0c0c400f1c03c7000d
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c003e003fb00fe00fcb03f2003cb00f2303c8c3f2
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc303f0f0fc333f0cc3c30c30c03c3c0f0c33c3
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 3907079257
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03c303f0c0003003c803f20030c00cd003c4000d00f3000300003000cc000c40032
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 14147079257
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd003700d03c4fccc0c70f10f330cc3330c0c00c0c3003333cc
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff00ff3c33f0c0ff000f3f23fc8cf20f373cd0fc83c3
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 5187135257
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd00f703d03c4fccc0c70f10f330cc3330c0c00c0c3003333cc
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003f3c33f0c0cf000f3f23fc8cf20ff73fd0fc83c3
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 7747135257
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ccfc333ff00c033300c0fcc33f30000c3303003cc333f0
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c40fcc0ff333fcc00f3033cccc3303ccccf33333cc
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff40cfd333f403fd33cf400fd30fc4cff1300f4c0fd
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf0ffcb3ff20c3cb30f200fc80fc3
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 10307135257
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc403d03c70f10fc70310cc4fcc0f333cc00c7331
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2ccc8f3203c83fdcff40fd0cf733dc3f4332
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c3cfc8ff2c30f3c3
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 20547135257
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c43fcccff3333cc00f3033cc03f3030cc0c033300c0ffc00030cc0c00ff0cffc330cc
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff03f0c03ff00fc830f2cc3c80ff203ff403fd30ff400fd03fc4c03d303f4cffd
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 23107135257
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f100f7031cf30fcc03c70cc3330c0c00c0c3003303cc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff3c33fc83c33f0ccf20fc83fd03f70fdcff73f2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 70343257
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc3033003ccc0f3000cc000c0000c3003300cc
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4003dc00f400f1c00c430313c0c700f1
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cec0fc8c3f200338c0f2c03f400f2c03c803f2
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0f0fc333f0c33c300f0f03c330f0c0fc3
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 76743257
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3100f3303cc30f3000cc000c0000cc003300cc
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30032003f700fd000c8003d3c0c400f1c03c4303d
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce3003800cec0338c3f2c03c803f2c0fc8000e
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc303f0f0fc333f0f03c3c030cc0c300f0cc3c3
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 86343257
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00fd00fc830ce3c0c400f1000c0030c00f30303d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 89543257
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c3100c00cc0f33c31
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7ff133c7cf13fc403d
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c13tll c13tlr
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff3bcce0338cce0f380f23ff7ffdf3f7f3d03f4cfd0ff43f2
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 92743257
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c433103303cc00c000c0c30031
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3fc7ff133c7cf10fc403d
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe303833203c83f23ff7ffd33f7cfd0ff4032
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c3ce3f3bfce0338cce0c38f0efc3bcce
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 118343257
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3003f403f20c3f800f1000c003cc3c0c4303d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 121543257
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f100f4c3d30c7c3100c00cc0f300f1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe33fbcfe3ff7ffd33f7cfd0ff43f2
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 124743257
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f403d30f7c3d30c7c3100c00cc0f300f1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffe0fc80fe0ff4ffdfff4cfe
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 102351257
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f80fc30c0fbf0fd00fc8f03e0c3f400f1003f7f030000c0f03000f30f0fd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 121551257
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xfc300fc8303e003c4003000f3000fd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 124751257
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c303e003f800fd000c003cc003c403f2
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 2627159257
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c03f203f0c300f003c400fd000c003cc300c430f2
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 5187159257
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00cf00f3c000f3000c0fc30c03c33f2003f403f2003c40030c00c003cc303c40003
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 11587159257
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0000c0fc30003c00fd000c003cc003c403f2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 14147159257
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f03f0ff0fd00fc8303f0c3f400f1003f7f030000c0f03000f30f0fd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 21827159257
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x303f00fc80fc3003c4003000f3000fd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 73479277
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c00ce0000c000d000c003cc003c403f2
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 73535277
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x32003f700fdc03c4c3cc003c4003d00f30c00c0c030000c000c03030c003303cc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c3fc303f0cc0c30c30f0fc30030c00cec033b03f2300c803f230fcb00c3
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 2639847277
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30003c00030003800ce00f0c00f1003c803cc000c000cc000c403f2
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 15439847277
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00ce03f0c00f1000c003cc0c0c403f2
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 102247277
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30032300cb00f130f3000f1000c8300c00f33000c000c0000c3003303cc
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c3fc30c30c0fc3c3f0c00c3c030c00fec0fc8c3f2c03f8c0c3
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 105455277
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33400320c3c400f1c03c4300dc0f30c00c00f30000c000c0c030c0030c3cc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c3fc303f0f00c33030f0fc3c0ffb00fe00ff8c3f200fcb03f2003f800c3
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 7788647277
noncomputable def c32tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c33f30c03c30330c00c33030c3cc30cf3003cc30f3030cc0003000cc30330f0cc3cf30
noncomputable def c32tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f330fcc33f33c3ccc0f30c3cc03f33cccc03330cccc30330ff0cffc3000ccf033003cc
noncomputable def c32tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c32tlll c32tllr
noncomputable def c32tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cbc0f20c3c800f23c0cbf032303cbfcf10f3c4fcf1333c700f1033c70cf1f33c43032
noncomputable def c32tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff2fcfc80ff20cfc8c3f2f0fc8f3f200fc8fcf2ff3cbccf2033c8ccf20f3cb03f2
noncomputable def c32tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c32tlrl c32tlrr
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c32tll c32tlr
noncomputable def c32trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf80f3ec3cf8f33ec0cf8333efccfbf03e0c0f8f03e000f83ff23ffcbfff2c00f8033e
noncomputable def c32trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fec0ff833feff3f83cfe3f3f803fe033f8f0fefc3fb00feffcf800fe0c3fb0cfe
noncomputable def c32trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c32trll c32trlr
noncomputable def c32trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0fcfc30ff0f0fc3fcf0c0fc333f0c33c300f0f03c33fff80ffec3ff83ffeffff8f3c3
noncomputable def c32trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcf03f3cf3cffcf3f0fcfc0f3ff0cf00f3c30cf0033f00cf3c33c33cf
noncomputable def c32trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c32trrl c32trrr
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3c3f0cc00), c32t⟩
theorem c32tlll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlll.values = true := by
  decide +kernel
theorem c32tllr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tllr.values = true := by
  decide +kernel
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c32tlll c32tllr (by decide +kernel) c32tlll_closed c32tllr_closed
theorem c32tlrl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlrl.values = true := by
  decide +kernel
theorem c32tlrr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlrr.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c32tlrl c32tlrr (by decide +kernel) c32tlrl_closed c32tlrr_closed
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trll.values = true := by
  decide +kernel
theorem c32trlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trlr.values = true := by
  decide +kernel
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c32trll c32trlr (by decide +kernel) c32trll_closed c32trlr_closed
theorem c32trrl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trrl.values = true := by
  decide +kernel
theorem c32trrr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trrr.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c32trrl c32trrr (by decide +kernel) c32trrl_closed c32trrr_closed
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 20588647277
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c0f800fe03f0cf032000c003cc003c403f2
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 7791847277
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c40320c300cc00c303000303cc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0cc0f333cc0300f80fe0ff80c3
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 15471847277
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f03f0cf0fefc3f8303f003f800f100fc8f031000c003ccfc0c430fe
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 20591847277
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff300c0fe0ff83c30fc80f133c40cc00c30300f3003e
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 2627071297
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30033c03f20000c00c3003c4000d000c0000c00f300032
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 2627135297
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fd00f40fd03c4fcc00c70f10f330cc3330c0c00c0c3003333cc
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03cfc3003c0cf0f0cff2c00c3f203cb0f2cfcb3c3
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2627151297
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03f203f0c003d000c003cc003c43032
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 3913447297
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0fc30003c00c300038000300f0c00f2003c4003200f3000300003000cc000c403f2
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 14147047297
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f10cf3333cc003c7300c000c300300c03003cc
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03ffc0fc30cfcb33f23000c00ff
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 15427071297
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcb00f10c034c032c0f30c3cc000c0c00c00f3000f1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff33f0c3fc3003fc0fc330fcb00030c30f0fc3
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 15427079297
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd0c037300d0cf3400f1000c3003000f30c0f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03ffc0fc30cfcb33f23000c00ff
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15427095297
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00fc8000303f0c00f1000c0000c00f30300d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 15427151297
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff003fc03f203f0c30ff3c0c8f03dfc0f400f1000c003cc0c0f7f032
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 15427183297
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03fc4303d003f400f1000c003cc03f3003f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc03f20cff40ffd0fff40ff2
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 15427199297
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff00fc80fc3003c4003000f30303d
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 18006247297
noncomputable def c48tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c3fc33cf3003c330f0c03cc30f30000c0c030f00c0cf30
noncomputable def c48tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f30ccccf333003ccf03300ccc0033300cc303330ccc
noncomputable def c48tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c48tlll c48tllr
noncomputable def c48tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c40cf1c33c4ccf10c3c4f0f1f0f3000f1c03c7f0f1
noncomputable def c48tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3833f23cfcbf3f2c0fc8c3f23f3c7fcf100fcbc3f2
noncomputable def c48tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c48tlrl c48tlrr
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c48tll c48tlr
noncomputable def c48trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c03c330f0fc3c30c00cf0030cf38f3cefcf3bf003
noncomputable def c48trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fcffc3fff0c003f33f0fcfc3fcf0c0fc3c3f0c3fc3
noncomputable def c48trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c48trll c48trlr
noncomputable def c48trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff00ff3c3fff0ff0fcffff3ffc0fc0f3fc3cfc00ff
noncomputable def c48trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffff0fff0fffcffff3cffff3ff3f3fffcff0cffc0fff
noncomputable def c48trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199935) c48trrl c48trrr
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 7 3 2 0x3f3c3f0cc00), c48t⟩
theorem c48tlll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlll.values = true := by
  decide +kernel
theorem c48tllr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tllr.values = true := by
  decide +kernel
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c48tlll c48tllr (by decide +kernel) c48tlll_closed c48tllr_closed
theorem c48tlrl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlrl.values = true := by
  decide +kernel
theorem c48tlrr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlrr.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c48tlrl c48tlrr (by decide +kernel) c48tlrl_closed c48tlrr_closed
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trll.values = true := by
  decide +kernel
theorem c48trlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trlr.values = true := by
  decide +kernel
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c48trll c48trlr (by decide +kernel) c48trll_closed c48trlr_closed
theorem c48trrl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trrl.values = true := by
  decide +kernel
theorem c48trrr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trrr.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199935) c48trrl c48trrr (by decide +kernel) c48trrl_closed c48trrr_closed
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 18038247297
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfcc0ff300fccc3f30cfccc0f30c3cc000c3c03000f33c3cc
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cff803f2c0fc8c3f2c03c4f0f13ff33ffcc003c7f0f1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc33ff0ccfc3f3f0c3fc3fc00c0fc33cffbf3fe3c00f0fc3
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc03ffc0ffcc3ffc03fc30ff0c0fcf03f003ff30ff
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 67063437
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30031003c7c0fc0c3f003fccc0f0f03c000c0f030fc0c0c0fc
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c303f0c03f20cf0f33c33c334c0f2f003430cdcc337c0f2
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 73471437
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30031003c7c0fc0c3f003fccc0f0f03c000c0f030fc0c0c0fc
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c303f0fc00e0cf0f33c3f03c803f2cc334f0cd303c8c00e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 79871437
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c703fcf0ff000f10c3f330fc000c3f0303c0f003fc
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc303f0f0fc3f3f0fc00e00fcb03f2f0fcb0003
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 86271437
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c00c0c30f0c3c3c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc800ec038ccdfff00f10337ccd
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 89471437
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3fcf00c0f0f03c3c3c3f0f0000c0f030fc0c0fcf0
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc4f03100cc433310f3f003fc003f030fc033f03031
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00380cf200fc8c00e0cf34f3cd00c3430cd3c33400f2
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3f33383cce00f0c0cce3033bc0ce0c338ccce
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 118271437
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3c03f3cfcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83c3c3fb03e03f83feff343cd3f34ccd03c43f1f3343f2
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 121471437
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff1f3c43f103c4ffcfff0cf1f3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c3cffb0fe0ff8ffec0fbfcd0fc83cd3337ccd3f340fe
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1347079437
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3ffc3c03f3cfcf0fff20f0f3f2f3343f23fc8fc3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 2627079437
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33370f1fff003103c400d
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fcbff2000c3f2cf340f2c3cb3f2
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00f3f0ffc3003c0cf
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 3907079437
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdc03c400cdf0ff003fcc0ff000f10c3f3003c3c0f3f030000c03030000f330fc
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc00ff3f0c0fc3c3f0cffc3c030fc3f20030c03f2000cb0032c0fcbc0c3
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 5187079437
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3370f13337ffccff0ffc03c7cfcc3f0cfcf0f0030f0c0c3c03f03fc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfc03c0cf0f3ffc3cf0cfc3000f3f23fcbff20f0c00f
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 7747079437
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c00c0c30f0c3c3c
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc83c3003cccdfff00f10337ccd
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 20547079437
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3c03f3cfcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3c3c0ff0ffff343cd3f34ccd03c43f1f3343f2
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 67095437
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf3c3cffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20f0cfcdf3343cdff37ffc03c43fc33f3cfc3ff0ccd
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 67103437
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3f3c03f3cfcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83c3ff37ccd3f340f2fc3430d3c34c0d03c400df034ccd
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 70311437
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03f0c03f20cfc4f0cd0cc3830fc00ff0c0f0000c3f0303c0f000f1
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 76711437
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f000fcc03f0c0fc0c0f3303c000c0f030fc0c0f03c
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20c33730cd3c33400f100ff303fc30ff300f1
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330ec0c38c30e0cc38c3f2303c803f2c0fc8030e
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3c0f0cc3c30cf0c0fc3
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 86311437
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340f10ff0ffcfff00cd
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff0e030c30eff343320fc8f0e
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 89511437
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83cd3f37fcd0334ccd0034c0df037ccd
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf0efc380c3303bc0e03c83f2003830e
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 92711437
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c30f3c3c0cf3f3c
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f34fcdff34ccdfff00f10337ccd
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3bf0e030fc0e0fc800e303830e
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 102311437
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340f10ff0ffcfff00cd
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff3e030c33eff343320fc8f3e
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 105511437
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7ffc0ff0ffc03c40fc33f0c3c00c3c30f0f3cfc
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0c3fe3cfbf3e3ffbfcd0fcbccdffc4ccd3f3433e
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 118311437
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e0f0c33eff343f23cf8ccdf3340f13ff3ffc0fc4fcd
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 121511437
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340f10ff0ffcfff00cd
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff3e030c33eff343320fc8f3e
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 124711437
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ffbffef3f80fe33f83fe3cf83f20cfbfcdf334fcd03cbf3e
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 3907119437
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f000fcc03f0c0fc0c0f3303c000c0f030fc0c0f03c
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20c33730cd3c33400f100ff303fc30ff300f1
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c75tll c75tlr
noncomputable def c75trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c0f0cc3c30cf0cc3f2303c803f2c0fc803c3
noncomputable def c75trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330fc0c3cc30f0cc3f3fc3c3f0ccfc30ff0c030f
noncomputable def c75tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c75trl c75trr
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75trl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trl.values = true := by
  decide +kernel
theorem c75trr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trr.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c75trl c75trr (by decide +kernel) c75trl_closed c75trr_closed
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 5187119437
noncomputable def c76tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f0f03cfc0f030fc003c300f0000c03030fc0c3003c
noncomputable def c76tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff333fc3cff3f3fc30ff3c3fcfc3f003fcc0ff033fc
noncomputable def c76tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c76tlll c76tllr
noncomputable def c76tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc400f1c03c403f1cfff0fffc33ff3cffc0fff3fffc
noncomputable def c76tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f200fcb03f230fc8f0cdf0fc400cdc0337f0cd
noncomputable def c76tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c76tlrl c76tlrr
noncomputable def c76tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200700) c76tll c76tlr
noncomputable def c76trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c0ffff20000c03030ffcb3ff2c3fc8cff2f3fc8fff2
noncomputable def c76trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc333f0fcfc30ff0c0fc3f0c0cc0c3f030f0fc3
noncomputable def c76trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c76trll c76trlr
noncomputable def c76trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3c00cfc033c03cfccc3cf30ffff0c000f0cc3ff30f
noncomputable def c76trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcff0f3c0fcfc3f3fcfcf
noncomputable def c76trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50127) c76trrl c76trrr
noncomputable def c76tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65475) c76trl c76trr
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c76t⟩
theorem c76tlll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlll.values = true := by
  decide +kernel
theorem c76tllr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tllr.values = true := by
  decide +kernel
theorem c76tll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c76tlll c76tllr (by decide +kernel) c76tlll_closed c76tllr_closed
theorem c76tlrl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlrl.values = true := by
  decide +kernel
theorem c76tlrr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlrr.values = true := by
  decide +kernel
theorem c76tlr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c76tlrl c76tlrr (by decide +kernel) c76tlrl_closed c76tlrr_closed
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200700) c76tll c76tlr (by decide +kernel) c76tll_closed c76tlr_closed
theorem c76trll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trll.values = true := by
  decide +kernel
theorem c76trlr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trlr.values = true := by
  decide +kernel
theorem c76trl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c76trll c76trlr (by decide +kernel) c76trll_closed c76trlr_closed
theorem c76trrl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trrl.values = true := by
  decide +kernel
theorem c76trrr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trrr.values = true := by
  decide +kernel
theorem c76trr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50127) c76trrl c76trrr (by decide +kernel) c76trrl_closed c76trrr_closed
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65475) c76trl c76trr (by decide +kernel) c76trl_closed c76trr_closed
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 7747119437
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f3f3c03f3c3c00f0c3c3cf03f003c3cf03cc003030c3c30fcc3ff0
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c303ff343f20f0fccd0334ccd03c43fc3ff3ffc0fc4fcd
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 9027119437
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfcfcf00fc33f03fc
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0034c0df037ccd
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c3c3003fc0f
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 11587119437
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f000ffcd0fcbccd03c4ccd3f343c3
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 14147119437
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0c3cf0f0cfc3fc3cf00fc00f000c3c3033c3ff0
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0f0c3f20c0c33f3f37ccd0f343f1fff00f13337fcd
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 20547119437
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3c3ff343f20cfcccdf3340f13ff3ffc0fc4fcd
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 21827119437
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf3c3c3cf00fcffc3cf00fc3f3000c3c3003c0c3c
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0f0c3f20c0c33f3f34ccdf3343f1fff00f10337fcd
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 24387119437
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343f23337ccd03c43f103343cd
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 86343437
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfcfcf033c3cf00fc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3383c30fc8ffdfff4ccef3f7c3d33f7c313ff3ffc03c43fd
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 89543437
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4331fcc4ffc33f3cfc0ff3ffc
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f7c3df3c4ff1ffc433d
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30f38fceff38ccefff40f20fcbcce
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 92743437
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3c3fc3ff000f3f3033c3c3000c0c303cc3cf0
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7cf1fff3c31fcc7cfc0ff00fc3cf3f3c33f0ffc
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f20ff4ffdfff40fd33f4f3d30f7c3dfcf7cfd
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0fcce3f3bfce3c3bf0e303bc0e0c38cce
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 118343437
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8cfef3f8cfdf0c40f1f0f7cfd
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 121543437
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f233fbcfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
