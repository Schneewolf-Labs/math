import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2542M : Machine 4 := unpackMachine4 20521557577
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0c8303e03ff800f1000c033fc3c0c433fd
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 20521581577
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd0cff400f1000c033fc3c0c40ff1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc0ffe0fff8303e0fff4fffdfc0c833fe
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 20521589577
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0c8303e03ff800f1000c033fc3c0c433fd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 20521461597
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d94001ecd53148007b355452001ecd629b000091d0000000ca0400055a3281b2ac00024753690000281b2ac03b5f2005480002812a6c03b5f2000000001800000dab460000280edaa48a6c03b5f215690000281
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x76d5a5d369000769755a4001da5eca880ed4be2a6203b52fa29880ed4be0152001da5c002800048e2a4a0000e0ad228000382545276be364a9b00ed555015276be3653149daf8d94d9476be364002b6ad48e
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22713948981) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db56d5a03b40038000), (unpackWindows 14 3 5 0x2cab45362a6cab4936959518a6254c53652a294c5202a40028000), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22713948981) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 20521477597
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 20521493597
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f031003c40ff10ccf03f3c000c003f003fc033fc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0fff8f0ff033fc303e3cf34ffcdfc0c833fe
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 20521501597
noncomputable def c2548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331000c4f0313f0c433fc000c003f003fc03ffc
noncomputable def c2548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34330d003c40ff1030343f0d
noncomputable def c2548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2548tll c2548tlr
noncomputable def c2548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff2fc3cbfcf2fcfcbf332fc0c83c32ff0cbff32
noncomputable def c2548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3f3fcf3ff03ffc00ff0f0f833fe0fff8f0ff
noncomputable def c2548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2548trl c2548trr
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2548t⟩
theorem c2548tll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tll.values = true := by
  decide +kernel
theorem c2548tlr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tlr.values = true := by
  decide +kernel
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2548tll c2548tlr (by decide +kernel) c2548tll_closed c2548tlr_closed
theorem c2548trl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trl.values = true := by
  decide +kernel
theorem c2548trr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trr.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2548trl c2548trr (by decide +kernel) c2548trl_closed c2548trr_closed
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 20521509597
noncomputable def c2549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2af880002810000000ca04b57b66d9d47d5ed9b675005480002812d5e03b6711f5780ed9c400000000600000366d180000a03b6690002b66d9d4
noncomputable def c2549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeb36cdf6405a9db37d9abea76cdf6405acdb37d9015336cecd6af5cdb3b35abd6001ecd40549db3b35abd676cecd6afa80077d9
noncomputable def c2549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81408641) c2549tll c2549tlr
noncomputable def c2549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d5e03b5739f5780f6aae2d5ed9daab9f57b676aae7d5e0002278002b676aa67c4a0000e08002800048e000ad9b5238b5780f6aae
noncomputable def c2549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabeb36cdafc05a9db36bfabea76cdafc05acdb36bfabe2001da5c0001db36972d5ed9b5739f57b66d5ce0152001da5c0004db3697
noncomputable def c2549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792853454) c2549trl c2549trr
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562562) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 8 3 5 0xabea02d6af8beaf2d5e02a40028000), c2549t⟩
theorem c2549tll_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tll.values = true := by
  decide +kernel
theorem c2549tlr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tlr.values = true := by
  decide +kernel
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81408641) c2549tll c2549tlr (by decide +kernel) c2549tll_closed c2549tlr_closed
theorem c2549trl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trl.values = true := by
  decide +kernel
theorem c2549trr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trr.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792853454) c2549trl c2549trr (by decide +kernel) c2549trl_closed c2549trr_closed
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562562) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 20521533597
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffcffff0f031fc3f033fc000c00ff0fc0f3f3fc
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0fff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 20521541597
noncomputable def c2551tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaee03b5f32ebbb5f17ac2a6f17c5eb2ebbc5f17ac000a03b6a90002c5f1aa40000000060000036ad18000011ab4600a9bb5f17ac
noncomputable def c2551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaeed7c56f40549db5bb50152f8d6ed6ebb80ed5bdbaee00026753758007bb55de60000a0400000032810001568ca057758007bb5
noncomputable def c2551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2551tll c2551tlr
noncomputable def c2551trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001238a9bc5f15d52a4a0000e0af3280003825dd6f8bef14a9b80ed5d54dd676bef157759dafbc54dd6f8bef14a9bb5f15d5
noncomputable def c2551trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd6f8be37d7759daf8df0152f8be37d375be2f8df000076d5a5c0003e35697000b1ab523805480076975de6001da5d3759daf8df
noncomputable def c2551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728421518) c2551trl c2551trr
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211500918205) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8d4edac5f16be2f8bced7c6ad6d5a03b40038000), (unpackWindows 8 3 5 0xbaee54dd779aeeb4dd602a40028000), c2551t⟩
theorem c2551tll_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tll.values = true := by
  decide +kernel
theorem c2551tlr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tlr.values = true := by
  decide +kernel
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2551tll c2551tlr (by decide +kernel) c2551tll_closed c2551tlr_closed
theorem c2551trl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trl.values = true := by
  decide +kernel
theorem c2551trr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trr.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728421518) c2551trl c2551trr (by decide +kernel) c2551trl_closed c2551trr_closed
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211500918205) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 20521549597
noncomputable def c2552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaea03b6712abab66f9ac2a6af9be6b2ababe6f9ac000a03b6690002be6f9a400000000600000366d1800000f9b4600a9ab66f9ac
noncomputable def c2552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d5737ceaf4054cdf3ab54d5676ceaf57559db3abd4d56001ead57558007ab55d620000a0400000032810001368ca040549db3ab5
noncomputable def c2552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2552tll c2552tlr
noncomputable def c2552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaead9bd738a9a80ed5ceaaea03b5738a9ab66f5ce000ad9b5238002be6d48e2a4a0000e0ab128000382000a000123aaba800089e
noncomputable def c2552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d5737cdf5d7559db37d7015337cdf5d355cdf37d7000076cda5c0004df3697aaeaf9bd73805480076975d62001da5d3559db37d7
noncomputable def c2552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728733513166) c2552trl c2552trr
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603580934845) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df33b66f9bdb37be6d6cda03b40038000), (unpackWindows 8 3 5 0xaaea54d5758aeab4d5602a40028000), c2552t⟩
theorem c2552tll_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tll.values = true := by
  decide +kernel
theorem c2552tlr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tlr.values = true := by
  decide +kernel
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2552tll c2552tlr (by decide +kernel) c2552tll_closed c2552tlr_closed
theorem c2552trl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552trl.values = true := by
  decide +kernel
theorem c2552trr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552trr.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728733513166) c2552trl c2552trr (by decide +kernel) c2552trl_closed c2552trr_closed
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603580934845) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 20521573597
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc3ffe3c3fc303e3fff7f0320cff8f0fd003c40ff10fff0003003fc033fc3c0c4f3fd
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 20521581597
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd03fc4f0fd0cff4f031000c00ff00cff000f1
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ffe3c3fc303e0fff4fffdfc0c833fe
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 20521589597
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0fff8f0ff0c0f8fffdfc0c833fe3c3f400f103fc433fc000c00ff03c0c4f3fd
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 21801453277
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc323f37fcd00f83cd03c70f130c403003330ccf0c73cd
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 21801453297
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff00fccfff0c8fcdff34c3e0f340f1c3c70cc00c00ccf0c73cd
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 21801453377
noncomputable def c2558tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a46d1b3401687b46cd12fa1ed1b34cbe87b46cd12fa0007b3400000000601e9900001800168001ecd32fa0007b34
noncomputable def c2558tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1520000a05e9946d15d82e651b45761e991ed15d8cbe91b46cd1e9900075d82e64001d760b991ed15d8
noncomputable def c2558tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304133704500) c2558tlll c2558tllr
noncomputable def c2558tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a5f68b6895e9780eda252e5e03b68972f4800091d0000000ca040005a2d2814bd2000247400280eda25
noncomputable def c2558tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbd2000df2405cda369454bd2000df252f4da369454bd203da5172f480f6945017203da5172f4da36945
noncomputable def c2558tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796676774437) c2558tlrl c2558tlrr
noncomputable def c2558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583050881) c2558tll c2558tlr
noncomputable def c2558trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a4a0000e08002da2da652a4a0000e0b2f4da2b7c9cbd203adf2405c80eb7c94bd368adf2405cda2b7c9
noncomputable def c2558trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7b472d9e97c6d14ae2e5f1b452b9e979ed14ae7a5e0001239e9780074ae2e5e001d2b8b979ed14ae
noncomputable def c2558trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2558trll c2558trlr
noncomputable def c2558trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bd2001da5cb97da368d20152001da5c002da368d2000a03da349e9780f68d22e5e03da349e97da368d2
noncomputable def c2558trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1731b45afd2f4c6d16bfcbd31b45aff2f49ed16bf00007b45a5c00046d16974bd27b45afc05c9ed16bf
noncomputable def c2558trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501606336151) c2558trrl c2558trrr
noncomputable def c2558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745348278) c2558trl c2558trr
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302584014793) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2d1b00f68da27b440038000), (unpackWindows 8 3 5 0x1725cbde97e5e94bd202a40028000), c2558t⟩
theorem c2558tlll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlll.values = true := by
  decide +kernel
theorem c2558tllr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tllr.values = true := by
  decide +kernel
theorem c2558tll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304133704500) c2558tlll c2558tllr (by decide +kernel) c2558tlll_closed c2558tllr_closed
theorem c2558tlrl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlrl.values = true := by
  decide +kernel
theorem c2558tlrr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlrr.values = true := by
  decide +kernel
theorem c2558tlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796676774437) c2558tlrl c2558tlrr (by decide +kernel) c2558tlrl_closed c2558tlrr_closed
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583050881) c2558tll c2558tlr (by decide +kernel) c2558tll_closed c2558tlr_closed
theorem c2558trll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trll.values = true := by
  decide +kernel
theorem c2558trlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trlr.values = true := by
  decide +kernel
theorem c2558trl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2558trll c2558trlr (by decide +kernel) c2558trll_closed c2558trlr_closed
theorem c2558trrl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trrl.values = true := by
  decide +kernel
theorem c2558trrr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trrr.values = true := by
  decide +kernel
theorem c2558trr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501606336151) c2558trrl c2558trrr (by decide +kernel) c2558trrl_closed c2558trrr_closed
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745348278) c2558trl c2558trr (by decide +kernel) c2558trl_closed c2558trr_closed
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302584014793) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 21865477217
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf34ff1ffc7c0dc3c43f100c3c3103c73f1
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff33fbcfeff37c3230fb003
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 22505477217
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f37c0d3fc7ff103370f10fc7c3100c0c3003c73f1
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff00fc0ffc3fccfef3fbc323f37fcd30fb033
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 21801509217
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f3f1fc03433cd003c433f1000c0f031fc0c4f3f1
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffff3e3c3fbf0fe03cf83f3e0c0f8f03efc0f8ff3e
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 22185517217
noncomputable def c2562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f100c3c31fcc7cf1
noncomputable def c2562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8fcd3337ccd0f37fcd
noncomputable def c2562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2562tll c2562tlr
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3ffff8303fcf8c3ef0f8f3ef3fbc3f
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562tll_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tll.values = true := by
  decide +kernel
theorem c2562tlr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tlr.values = true := by
  decide +kernel
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2562tll c2562tlr (by decide +kernel) c2562tll_closed c2562tlr_closed
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 22825517217
noncomputable def c2563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f3100c00f0f0c40f1
noncomputable def c2563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ff37c32fcc83cd0334ccdf334fcd
noncomputable def c2563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2563tll c2563tlr
noncomputable def c2563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c2563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2563trl c2563trr
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563tll_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tll.values = true := by
  decide +kernel
theorem c2563tlr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tlr.values = true := by
  decide +kernel
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2563tll c2563tlr (by decide +kernel) c2563tll_closed c2563tlr_closed
theorem c2563trl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563trl.values = true := by
  decide +kernel
theorem c2563trr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563trr.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2563trl c2563trr (by decide +kernel) c2563trl_closed c2563trr_closed
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 21801533277
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc323ff7ffdc0f83fd03c70f130c40303333cccf0c73fd
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 21801533297
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33fcc3efff7c32f0f83fd33c7cf1f0c40303333ccc03c4ffd
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 21801557217
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3230f8cff0ff4ffd00c3c3103c7ffd
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 21801589217
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc303e03ff833fd000c0f031003c7f032
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 22185597217
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0c83fdfcf7cfd3ff7ff1f3c43f1fcc40300cc3c3103c7c3d
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcfff3fbf3e33fbc3effc8c3e3cf8ffe
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 22825597217
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c03f0f0c7c3d
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f330f8cfe3ff8cff
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 23081453237
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cffcff8c3e0ff8ffef3370f13337c3100c300c03c7c32
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 23081453337
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337c3103c400c00c0c30f0c300c
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef337c3230f8ffe
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 23081453357
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff8c3e0ffbffef3340f13334c3100c300cf0c7c32
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 23081453437
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703c00c0c3000f3c31
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fef337c3230fb3fe
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 23081453457
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fe30f83fe3ffbccdc3c4ccdf0c4030c0f0c3103c7c32
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 23081453477
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a4a0000e080069d73e6dafda75cf9b7f1c8007e3de57e0002c7405c8007e3de57e000e367f148000281fb7803aeb3005480002818e780002a700000000180afec0000600b9e0000a9c037803aeb300000003281
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xafe275cf79e39e00075d7000a75cf79ff148007797fc7203ae7c805480077972e78001d75f95fae7b6c6afe203bf299bca8007fae0000b9eda5b3ca8000382000a000123abf8800048e000a03bf29805c80eb9f2
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2375788004226) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ae603ac0038000), (unpackWindows 15 3 5 0x1cafe39e173cfb7806f3f1c80b96f2b5fc6bf6800dfc5202a40028000), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2375788004226) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 23081453537
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c73fcc3f03fcf0c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3e33f8ffef0c8fcdff37ccdf034ccd0f34c3e
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 23081453557
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe30fbc3e3ffbccdf3c4ccd03c4030c0f3c3133c7c32
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 23081469217
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fe30f83fe3ffbc323337ccd03c403030c7c31c3c703e
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 23465477217
noncomputable def c2579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c0dfcc40f1f3c4f30fcc3c3000c0c300cc3c31
noncomputable def c2579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff203c8cf2f3cbfcdf0cbccd0334ccd3f37f32
noncomputable def c2579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2579tll c2579tlr
noncomputable def c2579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c3c3fffb003cc0fcfe0ff8f3e30fbc3efcf8ffe
noncomputable def c2579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffccff0ff00ff03f0cfccff
noncomputable def c2579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2579trl c2579trr
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tll_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tll.values = true := by
  decide +kernel
theorem c2579tlr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tlr.values = true := by
  decide +kernel
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2579tll c2579tlr (by decide +kernel) c2579tll_closed c2579tlr_closed
theorem c2579trl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579trl.values = true := by
  decide +kernel
theorem c2579trr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579trr.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2579trl c2579trr (by decide +kernel) c2579trl_closed c2579trr_closed
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 24105477217
noncomputable def c2580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f10fc43f000c0cf0f3c3c31
noncomputable def c2580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbfcdf3343cd3f37c32
noncomputable def c2580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2580tll c2580tlr
noncomputable def c2580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffec0cc3feffc8c3e33f8ffe
noncomputable def c2580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2580trl c2580trr
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580tll_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tll.values = true := by
  decide +kernel
theorem c2580tlr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tlr.values = true := by
  decide +kernel
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2580tll c2580tlr (by decide +kernel) c2580tll_closed c2580tlr_closed
theorem c2580trl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580trl.values = true := by
  decide +kernel
theorem c2580trr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580trr.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2580trl c2580trr (by decide +kernel) c2580trl_closed c2580trr_closed
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 23081493237
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c7f0cf0c4cf10c30c0cf0300f000c3030c3c0f0c
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbcfe0ffbffef0fbc3230f8ccdffc7c0df334cfe
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 23081493257
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1c3c4f0c00c030ccc33f0c
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33ff3fef0c8c3e0ff8ffe
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 23081493337
noncomputable def c2583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc33c0c00c000c303030c
noncomputable def c2583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0d03c7cf1ffc7f0d
noncomputable def c2583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2583tll c2583tlr
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffe0ff8ffe33fff3ef0f8f3effcbc32fccbcf230fbcfe
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583tll_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tll.values = true := by
  decide +kernel
theorem c2583tlr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tlr.values = true := by
  decide +kernel
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2583tll c2583tlr (by decide +kernel) c2583tll_closed c2583tlr_closed
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 23081493357
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff37f0323f3340c0d3c334f3cd3fcc4fc313ccc43f0c000c0330c3c0c400f1
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c3fc33fe0fff8fcff0c0fbf3f2fffcbf0f2fcccbff32ff3c83c3e
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 23081493437
noncomputable def c2585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f313cf3f3cf0c40f1
noncomputable def c2585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2585tll c2585tlr
noncomputable def c2585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c32f3343cd3f37f32
noncomputable def c2585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffefcfbcfe0ffbffe
noncomputable def c2585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2585trl c2585trr
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585tll_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tll.values = true := by
  decide +kernel
theorem c2585tlr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tlr.values = true := by
  decide +kernel
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2585tll c2585tlr (by decide +kernel) c2585tll_closed c2585tlr_closed
theorem c2585trl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trl.values = true := by
  decide +kernel
theorem c2585trr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585trr.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2585trl c2585trr (by decide +kernel) c2585trl_closed c2585trr_closed
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 23081493457
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7f3c00c033c3cf3c31
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3ef0f8ffe
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 23081493537
noncomputable def c2587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc30f3c3c00c00f00fc033c
noncomputable def c2587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c2587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2587tll c2587tlr
noncomputable def c2587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c2587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffefcf8cfef3fbffe
noncomputable def c2587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2587trl c2587trr
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tll_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tll.values = true := by
  decide +kernel
theorem c2587tlr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tlr.values = true := by
  decide +kernel
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2587tll c2587tlr (by decide +kernel) c2587tll_closed c2587tlr_closed
theorem c2587trl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587trl.values = true := by
  decide +kernel
theorem c2587trr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587trr.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2587trl c2587trr (by decide +kernel) c2587trl_closed c2587trr_closed
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 23081493557
noncomputable def c2588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c033030f033c
noncomputable def c2588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337c0d03c7cf1ffc7f0d
noncomputable def c2588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2588tll c2588tlr
noncomputable def c2588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2ff37c32fccbff2
noncomputable def c2588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffef3f83fe3ff8cff
noncomputable def c2588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2588trl c2588trr
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588tll_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tll.values = true := by
  decide +kernel
theorem c2588tlr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tlr.values = true := by
  decide +kernel
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2588tll c2588tlr (by decide +kernel) c2588tll_closed c2588tlr_closed
theorem c2588trl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588trl.values = true := by
  decide +kernel
theorem c2588trr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588trr.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2588trl c2588trr (by decide +kernel) c2588trl_closed c2588trr_closed
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 23465501217
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c7cf1ffc7c3100c033000c7f31
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff37f0df03430d3c34ccd
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f23ccbf32f3cbff2
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3c30ff8ffefff80ff
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 24105501217
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cf10fc7ff1f0c7f3100c03f000c40f1
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff37f0df03430d3c34ccd
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2590tll c2590tlr
noncomputable def c2590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3e3cfbf3e0fcbff23ccbf32f3c8c3e
noncomputable def c2590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f30ff8ffefff80ff
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590trl.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590trr.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 23081509217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0c8cf100c3c3103c7cf1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe0cf8f3efcf8ffe
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 23465517217
noncomputable def c2592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37ff13037c0dfcc40f100c0330f0c7cf1
noncomputable def c2592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbfcd3337ccd3f37c32
noncomputable def c2592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2592tll c2592tlr
noncomputable def c2592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c2592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2592trl c2592trr
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592tll_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tll.values = true := by
  decide +kernel
theorem c2592tlr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tlr.values = true := by
  decide +kernel
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2592tll c2592tlr (by decide +kernel) c2592tll_closed c2592tlr_closed
theorem c2592trl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592trl.values = true := by
  decide +kernel
theorem c2592trr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592trr.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2592trl c2592trr (by decide +kernel) c2592trl_closed c2592trr_closed
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 24105517217
noncomputable def c2593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0343f1ffc4c0dfcc40f100c03f0f0c7cf1
noncomputable def c2593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf3203cbcf23f37fcdfc34ccdf337c32
noncomputable def c2593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2593tll c2593tlr
noncomputable def c2593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c2593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2593trl c2593trr
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593tll_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tll.values = true := by
  decide +kernel
theorem c2593tlr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tlr.values = true := by
  decide +kernel
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2593tll c2593tlr (by decide +kernel) c2593tll_closed c2593tlr_closed
theorem c2593trl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593trl.values = true := by
  decide +kernel
theorem c2593trr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593trr.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2593trl c2593trr (by decide +kernel) c2593trl_closed c2593trr_closed
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 23081533237
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3100c3030f0300f1
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3ef0f8ffe
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 23081533257
noncomputable def c2595tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1520000a04b3ab56f82cac2af5be0b0b3abd6f82cac2a03b60b0b3a80ed82c00000000602b0a800081c2cea0002072b0ab56f82c
noncomputable def c2595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d60b7aeaf67581dababd016676aeaf61582debabd9d60001ead40598007ab59d600000a0400000032818560001ead61581dababd
noncomputable def c2595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291365053057) c2595tll c2595tlr
noncomputable def c2595trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ceaf5bd70ab0ab56f5c22cead5bd70ab0abd6f5c2000a03b669ab0a80ed5c22a4a0000e0ab028000382000a0001238b3a80ed5c2
noncomputable def c2595trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166b7adf5c0599dab7d78560b7adf5e7582deb7d79d60001da5e1581dab7d7000af5be73805480076978560001da5e7581dab7d7
noncomputable def c2595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727120334) c2595trl c2595trr
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24073124541) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf5bdab780ed5bd676ac0038000), (unpackWindows 8 3 5 0x2ceb5854059ceb0856002a40028000), c2595t⟩
theorem c2595tll_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tll.values = true := by
  decide +kernel
theorem c2595tlr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tlr.values = true := by
  decide +kernel
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291365053057) c2595tll c2595tlr (by decide +kernel) c2595tll_closed c2595tlr_closed
theorem c2595trl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595trl.values = true := by
  decide +kernel
theorem c2595trr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595trr.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727120334) c2595trl c2595trr (by decide +kernel) c2595trl_closed c2595trr_closed
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24073124541) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 23081533337
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4c0c00c000cf033cfd
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 23081533357
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0c8c3e3ff8cfd30f7c3df0c4030f0c3c0c03c7cfd
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 23081533377
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc3e0ffbffef0c8cfdf3f7c3100c3c0c03c4c3e
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 23081533397
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfdf0c40f100c3c30f030c3d
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 23081533437
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff8c3e0ffbffef3f40f133f7c3c00c3c30f0c7c32
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 23081533457
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 23081533477
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 23081533537
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8ffd33f7cfdfff4cfe
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 23081533557
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 23081533577
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c30f0f00f1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe30f8cfef3f8ffe
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 23081533597
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f7c3100c3c3c03c7c32
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 23081541217
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffe30f83fefff8cfdf3f40f100c3c31f0f7c32
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 23081549217
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0f83fefffbcfdf0c80f100c3c3133f4c3e
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 23145557217
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 23785557217
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 23081573237
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff30f83fe33f7cfdf0cb3fe
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 23081573257
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f43f1c0f7c313f33fcc03c7cccffc0ccc0fc003033c3cf03fc03cc
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8c3e33f8ffefff73fd3ff7cfdc3f4cfd0ff7c32
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 23081573277
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4c3d30c7c3103c73cc3f330cc00c00cc0f33fcc
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffcff8ffefff80fec3f803ef3f7c3230f83fe
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 23081573337
noncomputable def c2614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330f0cfc30ccc3033c0c00c0330003030c
noncomputable def c2614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7f313f33fccf0c40f1
noncomputable def c2614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2614tll c2614tlr
noncomputable def c2614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f3f4ffdfff7f32
noncomputable def c2614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffefcfbcfe0ffbffe
noncomputable def c2614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2614trl c2614trr
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614tll_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tll.values = true := by
  decide +kernel
theorem c2614tlr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tlr.values = true := by
  decide +kernel
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2614tll c2614tlr (by decide +kernel) c2614tll_closed c2614tlr_closed
theorem c2614trl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614trl.values = true := by
  decide +kernel
theorem c2614trr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614trr.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2614trl c2614trr (by decide +kernel) c2614trl_closed c2614trr_closed
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 23081573357
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf400f100fc4f03d0f33033cc000c00cf00c330f031
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc30fe0f3f833fe3f3f7f03203cf4ff3d3c3f4303e
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 23081573377
noncomputable def c2616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c7f3cc3c0c433cc000c0f0ccfc330f3cc
noncomputable def c2616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7f03d3c3f4f3f13c3c7f0f10cfc7f3f1
noncomputable def c2616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2616tll c2616tlr
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fff3fe3c3fc33fe3c3fbf0fe3cff8ff3e03cf83f3e3ccf8303efc0f8333efccfbff3e
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2616t⟩
theorem c2616tll_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tll.values = true := by
  decide +kernel
theorem c2616tlr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tlr.values = true := by
  decide +kernel
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2616tll c2616tlr (by decide +kernel) c2616tll_closed c2616tlr_closed
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 23081573437
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fcc3e33f7cfdf0c83fe
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 23081573457
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4ffc00c03fcfff3cfd
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 23081573477
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef0c8c3ef0f83fe
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 23081573497
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4ffc00c03fcfff3cfd
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 23081573537
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3ef3f4ffdfff4cfe
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 23081573557
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f10fc43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3e0ff4ffdfff4cfe
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 23081581217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff43f100c3c3103c7c3d
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3e33f8ffe
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 23081589217
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbcfdf0c80f100c3c3133f4c3e
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 23465597217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbc32fcc8ffd33f7cfdfff7c3df3c7ff1fcc40300cc3c3103c7f3d
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcff0ffbf3ef3fbc3effc8c3e3cf8ffe
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 24105597217
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0c8cfdf3f4ffd03c43f100c03f0f0c7c3d
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe30f8cfe0ff83f3
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 24425445237
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3fff0cbc3103c40cc00c000c0f30c3e
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 24425445297
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c7c3230f83cc00c000c0333c31
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0c03f03ffcff
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 24425445497
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3f03ffcff30f80f1f0c83fc00c00fcf0c43c3
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 24745501217
noncomputable def c2630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c3100c033000c7f31
noncomputable def c2630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbf0d3037c0d3c37ccd
noncomputable def c2630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2630tll c2630tlr
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0c0fff3ffcfe3cfbf3e30fbf32f3cbff2f0fbffe
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630tll_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tll.values = true := by
  decide +kernel
theorem c2630tlr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tlr.values = true := by
  decide +kernel
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2630tll c2630tlr (by decide +kernel) c2630tll_closed c2630tlr_closed
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 24745509217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbccdf037f0dff340f1f3c7c3100c0330fcc7ff1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 24745517217
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcf2ffcbc32f337fcdfccbc0df3c7ff1fcc40300cc3c3103c7f0d
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 24745541217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbcfdf0f7f3dfff40f1f3c7c3100c0330fcc7ff1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 24745549217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbcfdf0f7f3dfff40f1f3c7c3100c0330fcc7ff1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 24745557217
noncomputable def c2635tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173bbe2dac55cee7cbeb14055be2d9a15cee03b6b1573bb62dac50000000ca0400035032810000000060000045a818001560000a04055b62d9a1
noncomputable def c2635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x76c5a5cab9e5f1bb60000d8b500c0558007697000b16a1638ab99db1bb65cef9cbeb14ab28000382000a0001638ab9c5b1bb6
noncomputable def c2635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596594518725) c2635tll c2635tlr
noncomputable def c2635trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x277a9f39cbf9deb1ce72fe77a80f9cbf9dead8e72fe77abe39cbf9dea76c72de77ac5b1cb7000a03b62bc002be2d8af9dea001f2de77ae5f1cb7
noncomputable def c2635trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ae79cbe37d73be7397d72ae67cbe37cab9c72f8df5ceef8e5f5d73b9f397d7015797c5b3d73b80f97d75ceed8e5f5d73bc7397d7
noncomputable def c2635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713051176127) c2635trl c2635trr
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73078423) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x339cc7393e72f8e5b1c80f9cbe316c4ed8e72f8e5e7cbdf16b62d01db16a00038000), (unpackWindows 5 3 5 0x2e772ae602ac0028000), c2635t⟩
theorem c2635tll_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tll.values = true := by
  decide +kernel
theorem c2635tlr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tlr.values = true := by
  decide +kernel
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596594518725) c2635tll c2635tlr (by decide +kernel) c2635tll_closed c2635tlr_closed
theorem c2635trl_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635trl.values = true := by
  decide +kernel
theorem c2635trr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635trr.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713051176127) c2635trl c2635trr (by decide +kernel) c2635trl_closed c2635trr_closed
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73078423) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 24745581217
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8ffdfff7cfdfcf4cfd0ff7ff1f3c43f1fcc40300cc3c3103c7c3d
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83c3f3ffcfefcf8cfef0fbcf2ffc8c3e3cf8ffe
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 24745589217
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf2fff7f3df3f7c32ffc40f1f3c7c3100c0330fcc7c3d
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3ff3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 24745597217
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fccbcfdf0f7f3dfff40f1f3c7c3100c0330fcc7ff1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbc3effc8c3e3cfbffe
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 24809445217
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3ff3fcbc3233c833100c3c3103c4c3e
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 24873445217
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff0330c0fc33c3fc033203cc800f1000c0f031fc0c8303e
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 25065445237
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4fcc0f333ccff330cc333300c00c000c0333ccc
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f3f0c8c3ecfcccff
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
