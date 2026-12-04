import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def c422M : Machine 4 := unpackMachine4 5826371287
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb6599d505c96000a592d45e599648b5160165921725e599648002c01675400000119b1c00019466c72d45800010000000000401725800010001e200010217258059648
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92e42cb32b68b90b2ccad92e4000b2b68b90002cad05a8000b2b4078805946801e396651a1725b32c9645c962cb2592d458b2c964b516ccb25900000002201
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3111032727908) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92e4000162e8b9000058b0000cce9d64000004438200019d38e080038b28cc5000ecca331416a332ccad92e4ccb32b68b9332ccad000e00233140000b3a759
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c2ca299c00b3328a67000e2cea2ec003b33a8bb002c002299e8b900595b392e596656cc16a65995a305a8000168c16a00595a392e401656ce8b965995b3
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534483) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97185352877) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcce859d659900b2ccb05963328165000200010000), (unpackWindows 8 3 5 0x2c0b528b94972b516b92c0038000), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3111032727908) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534483) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97185352877) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 8386371287
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03230cc0010003c000330c3d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 9666371287
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03230cc0010003c000330c3d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 10946371287
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03230cc0010003c000330c3d
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 12226371287
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10303cc00330f000000c00f003f00
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33003c03200f4c3d3cf4033
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 14786371287
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc0f3000cc3c03f000000c00f0000c0
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcf3d00f4c3d0cf4032
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 17346371287
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df330001c0070cc0003c000330ccc
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ffc3200cb03230c8c33
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 18626371287
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03230cc0010003c000330c3d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 21186371287
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3ccc03f00c8c3d3cf4c330007cc00333f000003c000300301
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 22466371287
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x788b2cd5401e2ccb35523a5e5996488e960165921725e59964801e200235500000119b1c00019666c723a5800010000000000401725800010001e200010217258059648
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b90b2ccadd2e42cb32b74b90002cad000000088064b90002cad3c74000b2b63a5b32c96401e201659a23a58b2c9648e96000a5917258b2c9645c96ccb2590078e599668
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590614305124) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b9000058bd2e4000162c00022ae38200019655d6400000443820000cab8e080038b2ccc5000eccb3314f1d332ccad92e4ccb32b74b9332ccad000e00233140000115759
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c2cb2b9c00b332cae7000e04562ec003e5958bb002c0022b9e4b965995b3d2e596656cf4b900595b33c74000168e4b900595b33c7401656ccf1d65995b3
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534483) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038588497069) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x659900b3965408ab32c165800200010000), (unpackWindows 8 3 5 0x3c75a5ca4b900f18e96b92c0038000), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590614305124) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534483) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038588497069) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 25026371287
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3000cc00f3033cc00c30330c00000330003c000f0c0
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30103330cccc0000400cccc030330cccc30c0cc
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033cccf40032030c8c33d0c0f7303d00cf4333d
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033f000ff003f00cfc0cf30cccc00f3303ccccf3
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 706371327
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf3330f4f3d00cbcc003303000003c00fc00001
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 706371347
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf3330f4f3d00c80cc0007f000003c00f300301
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 715971367
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cb303d00004303d000c800cc30330f00c00000f000fc033c0cc
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cf3033fc03830330c3cc300ecc038f3320cccb3332fccc8f00e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 706371387
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330cccf3d30f433d00c8001f3000cc0300000f003f003300301
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 706371427
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3d00c80fc0003c0030f0001
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 706371447
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3330f403203f0000f000001
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 709571467
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e30ccc3d00c800e03f00010003000f000c01
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 712771467
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc0e30cfc3200c8c323038c3d000700133f0000f0000fcf3f3c3d
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 715971467
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0001c0070fc0003c0003f0cfc
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cfc3200cb03230c8c0e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 725571467
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f0c3c0003c0000f3c3c
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cfc32f0f403230c8c0e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 728771467
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccf0e30cc03230f4f3d303830103f00010300000f003f00f30003d
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 731971467
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e30380010003c0003f0c3d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 741571467
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230f80010003c0003f0c3d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 744771467
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403230f80010003c0003f3c01
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 747971467
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f8032f0cbc3e30f7cfc00040fc0003c0033f3c3d
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 751171467
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3ef0f4032f0fbcfc00040fc0003c0033f0c3d
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 757571467
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230f80010003c0003f0c3d
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 760771467
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x7fc003f3cc00003c00fc003c0
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf3e30cc03230f4f3d03f4c3e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 3266371487
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303fc3200c8c3230ccc3d000700133f0000f0000fcf3f3c3d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 4546371487
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0001c0070fc0003c0003f0cfc
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc3200cb03230c8c33
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 5826371487
noncomputable def c453tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30330c03c303f0000000330003c00030c0
noncomputable def c453tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf3f03ccccf3fcc00f3033cc03f303303c
noncomputable def c453tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c453tlll c453tllr
noncomputable def c453tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f3f0fc033f330fc303f3c0fc0c3f0f0fc
noncomputable def c453tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f40301300f7fcfc0f3f33cfc3f3f00001
noncomputable def c453tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c453tlrl c453tlrr
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c453tll c453tlr
noncomputable def c453trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf7c33d0ccf4033dcc0f4f03dfc0f4c33d
noncomputable def c453trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cc30333c0ccc033fccf40032030cbc033
noncomputable def c453trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c453trll c453trlr
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3ff00fcc03cf00f0cc3ffcf3f33ccfcf3fc3ccc0f3f03ccf0f3333cc300f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c453t⟩
theorem c453tlll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlll.values = true := by
  decide +kernel
theorem c453tllr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tllr.values = true := by
  decide +kernel
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c453tlll c453tllr (by decide +kernel) c453tlll_closed c453tllr_closed
theorem c453tlrl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlrl.values = true := by
  decide +kernel
theorem c453tlrr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlrr.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c453tlrl c453tlrr (by decide +kernel) c453tlrl_closed c453tlrr_closed
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trll.values = true := by
  decide +kernel
theorem c453trlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trlr.values = true := by
  decide +kernel
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c453trll c453trlr (by decide +kernel) c453trll_closed c453trlr_closed
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 8386371487
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f403230cc0fc0003c0000f0001
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 9666371487
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303c03230f4f3d30cc30103f00010300000f003f00f30003d
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 12226371487
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc07cc003f00013c03f000000c00f0000c0
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3ccc00f303c03330f4f3d00c8c33
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14786371487
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03230cc0010003c0003f0c3d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 17346371487
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30cc032f0cbc3330f7cfc00040fc0003c0033f3c3d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18626371487
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc33f0f4032f0cfcfc00040fc0003c0033f0c3d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 21186371487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03230cc0010003c0003f0c3d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 22466371487
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x7fc003f3cc00003c00fc003c0
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fc03230f4f3d03f4c33
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 25026371487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330004c3d00c8cfc0003c0003f0ffc
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 706371527
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf333cf430130f403203f03c0ff03f000003c00f300001
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 706371547
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x43fcfff00fc0003c00f0f3cfc
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc03230f4cfd3ff4332
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 3266371567
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301f3000fc00040c00003c00fc00cc0
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c333cccf3d30f433dccf4032
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 8386371567
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0cf00fc0007cc00003c00fc0003c
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3cc3300c80f20fc8f33
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 9666371567
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc333ccc0320cf4f3d0fc830103f00010300000f003f00f300c3d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 12226371567
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc07cc003f00013c03f000000c00f0000c0
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30ccf330c3c3f230f4f3d00c8033
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 21186371567
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0320fc8c330ff00010003c0003f0c3d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 22466371567
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301ff000fc0007cc00003c00fc003c0
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc3f23cf43fd00c8c33
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1986371587
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c03230cc3f333f00010003c0003f0c3d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 3266371587
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x40fc33f0ffcf3003c00003c00fc03fc0
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ccf330fcc3fd30f4f3d03f4032
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 5826371587
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x430103f0c3c3cf0cfc3303f000303c000000c003c03cc0
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c0f30fcc30f0ccc03330ccf3d30f433d00c8f33
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 8386371587
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3fc003f3f000003c000c03cc0
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf330fcc0320004c3d3cf4c33
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 9666371587
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff00fc33f3cc00003c00fc03fc0
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf330fcc0320c04c3d3cf4c33
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 12226371587
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc3ff0fc0ff000fc0300cc00003c00fc03cc0
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3333ccc3f33cf40320c04c3d0cf4c33
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 14786371587
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03230cc3f333f00010003c0003f0c3d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 16066371587
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff00c8cfd3ff4c3300043fc3ff00fc0003c0033f0c3d
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 18626371587
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320004c3df0f4cfc0003c0003f3cfc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 21186371587
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcff000fc33f3cc00003c00fc003c0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf330fcc0320c04c3d3cf4c33
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 22466371587
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0001f3f00fc33f0ffcf0f03c0ff03f000003c00f303f3c
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff3fcccf30fcccff30cc0320cc8f3d0f04c3d0ff4f33
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 25026371587
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffcc3d00c8c3333f0ffc0003c0003f0001
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 706379227
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x61a51761f1d6177da5c49a51761f1d60051a5c85d0005141a60051a5c6985df6970b4977da4485d00050e0b48021a441cb21148d00000002001cb0002021268000e201cb7d148d1868001450
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1d6177e2692d25df89a5a6177e26969801489a401d77d12d2d200e89a5d600522690007d134740011344010002113476175f5d87c49a7d761f1869f5d87c000002100401c02112d
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 143701432444) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0xd1070285d7d77e1400021070249a7d77e1617545df851cb7d77e15869f5df8549a5177e15d8577d7751cb5177e14b8577d7756a10145dd5d840517756a15df5dd586945df85
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1d8577dd8b2e15df762da8577dd8b6a1014762c01d134b132e100e762dd84051d8b85d7e28589269f8a16261a7e2858986948a1621cb7e2852926948a16285d522858801c008b13
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30818214218) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49459566453) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 6 0x5df7d75170147d121100e44d008002000), (unpackWindows 12 2 6 0x7616a12e185d61a49a7586982d21cb007000), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 143701432444) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30818214218) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49459566453) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 709579267
noncomputable def c484tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba0045dd30076811774c6ada045dd320b6811774c82da0001081ae800004200000000040007680004086ada00010820e80000420
noncomputable def c484tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179de67400022f320100013bcc804000011799d6ba179ddd320e85e7774c01db79ddd31ab6de7774c82db79ddd300000002201
noncomputable def c484tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261301425996) c484tlll c484tllr
noncomputable def c484tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0022ed60b6de779ad6ba179de6b60e85e779ad83a0045e6b4076de779ad6ada045e6b60b681179ad6ba0045e6b5ab6de779ad
noncomputable def c484tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5cef3bb574168bceed4003cef3bb53b573bceed4ed5a2f3bb55b560022ed5d058008bb5000e8bceed56d5a2f3bb5
noncomputable def c484tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383679925) c484tlrl c484tlrr
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810746797) c484tll c484tlr
noncomputable def c484trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x110e08ed74ef3a415b5d3bce905d074ef3a413b5c8bce9056d722f3a413b5c00229056d70008a41741c0022905d0722f3a41
noncomputable def c484trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83a179d16e9ab6de745ba82db79d16e9ae85e745ba6ba004516ea0e801145ba01da04516e9ab681145ba82da04516e8076de745ba
noncomputable def c484trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98976642) c484trll c484trlr
noncomputable def c484trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8bcda4d6d74ef385e741d3bce17800380026935b5c8bce179d0722f385e5b5c0022179d07000885e3b5c8bce178ed74ef385e
noncomputable def c484trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d05cef36d374168bcdb4ced5cef36d35b573bcdb4ced5a2f36d33b560021b4d6d580086d374160021b4d6d5a2f36d3
noncomputable def c484trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022310035) c484trrl c484trrr
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019786332254) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994424007605) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 13 3 5 0x41d06ba0e8396d71dae82dad5b4076ba0b5b5676ac0038000), c484t⟩
theorem c484tlll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlll.values = true := by
  decide +kernel
theorem c484tllr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tllr.values = true := by
  decide +kernel
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261301425996) c484tlll c484tllr (by decide +kernel) c484tlll_closed c484tllr_closed
theorem c484tlrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrl.values = true := by
  decide +kernel
theorem c484tlrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrr.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383679925) c484tlrl c484tlrr (by decide +kernel) c484tlrl_closed c484tlrr_closed
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810746797) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trll.values = true := by
  decide +kernel
theorem c484trlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trlr.values = true := by
  decide +kernel
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98976642) c484trll c484trlr (by decide +kernel) c484trll_closed c484trlr_closed
theorem c484trrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrl.values = true := by
  decide +kernel
theorem c484trrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrr.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022310035) c484trrl c484trrr (by decide +kernel) c484trrl_closed c484trrr_closed
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019786332254) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994424007605) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 712779267
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0700103070c1f333fcc0003c00f030001
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fdff0403d30f70fd
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0c3b3323ccbf3230cbc32fff4032c0c8332
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cf38c333c3bf0ec33bc33
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 715979267
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x110e08f190b77c517c642ddf14632a005bbb50000056ee765468002da5000e002b714000000220101e2056e5722f8815b95c01e2016e5700000000100a352000040007880005088be2016e5700002b77201
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c5eadde38df178b778e33c5eadde38c003ab77893000e000a24c0038b778933c5e2dde38df19000aa6e7c64000a9b8f19000aa6e8be3bbe1f2a32a000068a8ca80001aa8078eef87ca3c64000a9ba5468000483
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116278146) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x56c02dab7716ee00280010000), (unpackWindows 10 3 5 0x232a3e323c6517c4078be2f3c5f2a340038000), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116278146) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 719179267
noncomputable def c487tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330f00c0000030003c003f00c
noncomputable def c487tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c100f0703c130f04c0c1c000400c1c0307c0c1
noncomputable def c487tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c487tlll c487tllr
noncomputable def c487tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd0c0f7303d003f4003dccf04f3c1fcf07003d
noncomputable def c487tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80332c0cc8c032f03f40032c00cbc032
noncomputable def c487tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c487tlrl c487tlrr
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c487tll c487tlr
noncomputable def c487trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f32c3cc8cf32f3ccbf3320cccb33323ccc80f32
noncomputable def c487trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3b0f0e33c3bc00e3fccbff32300380f0e
noncomputable def c487trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c487trll c487trlr
noncomputable def c487trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3cc0cc30f3cc3cf0033cfc38ff0effc383033
noncomputable def c487trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c487trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c487trrl c487trrr
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c487t⟩
theorem c487tlll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlll.values = true := by
  decide +kernel
theorem c487tllr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tllr.values = true := by
  decide +kernel
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c487tlll c487tllr (by decide +kernel) c487tlll_closed c487tllr_closed
theorem c487tlrl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlrl.values = true := by
  decide +kernel
theorem c487tlrr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlrr.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c487tlrl c487tlrr (by decide +kernel) c487tlrl_closed c487tlrr_closed
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trll.values = true := by
  decide +kernel
theorem c487trlr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trlr.values = true := by
  decide +kernel
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c487trll c487trlr (by decide +kernel) c487trll_closed c487trlr_closed
theorem c487trrl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trrl.values = true := by
  decide +kernel
theorem c487trrr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trrr.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c487trrl c487trrr (by decide +kernel) c487trrl_closed c487trrr_closed
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 725579267
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc33f3000c80f32f003803c10c0f4f0cc00000f0000000400fd
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 728779267
noncomputable def c489tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75da8a65d30076811974c75da0465d30076a29974c75da0452901d76a294a4000000000400076800040875da0022901d76d294a40
noncomputable def c489tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11999d0000000880400023332010000ad4c804076cd5a74c75db4a65d30076c15a74c75db0569d31d76cd5a74c
noncomputable def c489tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896213324) c489tlll c489tllr
noncomputable def c489tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d76a29053901da04414e5d76811053901da8a414e5aeba294cb50001356a6740038008cb56bae04532d5aebd294cb5
noncomputable def c489tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed752999dd3b5c8a66776ed722999dd3b5d4a66774076ab5353975db4a414e4076d33353975db4ccd4e5d76ab53539
noncomputable def c489tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896175929) c489tlrl c489tlrr
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68528541) c489tll c489tlr
noncomputable def c489trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6baf482b4d8003a20ad366bae882b4d8003d20ad3600000110e080006664382bb5d056a774ed74d5a9ddbb5d356a7740006a64382
noncomputable def c489trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed722948663b5c045219aed701148663b5c8a52198ed700088666baf99ab4d8003ea6ad366bafa9ab4daed70008866
noncomputable def c489trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046916406) c489trll c489trlr
noncomputable def c489trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed76a6abea3b5d99aafaaed7666abea3b5da9aafa8ed7520abeabb5d4a52198ed7220abeabb5c882afaaed7520abea
noncomputable def c489trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aebab536ab6baf4a41aadaeba3336ab6baf4ccdaadaeb81106ab000e8ccda4c003d333693000ead4da4daeba2906ab
noncomputable def c489trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533971) c489trrl c489trrr
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019872888934) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019854825949) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x4d5a82b54a6514c8119a5288a5008a2b53a6668cce94822900221a9ab335520a441400200010000), (unpackWindows 7 3 5 0xd75eed71dae75da03b40038000), c489t⟩
theorem c489tlll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlll.values = true := by
  decide +kernel
theorem c489tllr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tllr.values = true := by
  decide +kernel
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896213324) c489tlll c489tllr (by decide +kernel) c489tlll_closed c489tllr_closed
theorem c489tlrl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlrl.values = true := by
  decide +kernel
theorem c489tlrr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlrr.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896175929) c489tlrl c489tlrr (by decide +kernel) c489tlrl_closed c489tlrr_closed
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68528541) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trll.values = true := by
  decide +kernel
theorem c489trlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trlr.values = true := by
  decide +kernel
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046916406) c489trll c489trlr (by decide +kernel) c489trll_closed c489trlr_closed
theorem c489trrl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trrl.values = true := by
  decide +kernel
theorem c489trrr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trrr.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533971) c489trrl c489trrr (by decide +kernel) c489trrl_closed c489trrr_closed
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019872888934) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019854825949) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 731979267
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f320100013bcc806abade7774c01db79ddd31abade7774c00000008804076811774c6aea045dd31aba8000420000000004000768000408aaea0001082aba811774c
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b560022f557558008bd5000e0022ed4003a2f3bb5000f3bceed4076de779ad6aeb79de6b5aba81179ad000179de67407681179adaaea045e6b6abade779ad
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1145245) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed7000885e5d5c0022179abade705baaaea04416e8076de705baaaeb79c16e80005e6438201da04416e9755cef3bd55d568bcef54ed5cef3bd500000110e09aba81105ba
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b573bceb0d755cef3ac35d560022b0ced5a2f3ac35d568bceb0c003a2f3693000f3bcda4d7574ef385e5d5c8bce178ed74ef385e000e0009a4ced58008ac3
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019822946398) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019420294101) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 7 3 5 0x155d5aba80ed5d5676ac0038000), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1145245) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019822946398) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019420294101) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 735179267
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303f3c03fc03ff00fc303fc003cc03f00000000f0003f003f300
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f40fc10c0f4f03d3ff3000013c330fccc3cf3003c1
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30ef3c380f32f003bcc0e0f3f403fd3fcf400fd0c3f40032
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffccfc333ccccff330c0ccf033f333bc3cef3f383c33
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 741579267
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc100f0400013c330fccc3c304f0c0cf300f000000033000cc300fcc0
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc33f3f00fbc33e0ccf80cfd000c8333d0c0f7c33d003f40f32
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0x3c3f00), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 744779267
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f070013004cc1f333fcc0003c00f030001
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf0f40fd3f07fc130f70fd
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf8f32fcc803ef0c833200cb03230cb332
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cff8c333cfbf3ec3fbc33
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 751179267
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f7c0fdfcf04303dcc0f4000100f04f0cc00000f000fc330f3c1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc3033cc0cc33f3cfcf8ff3e03ccbc03e0fcfbff3e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 757579267
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3f330000100f04fcc000000f0003c300f0cc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcfc33e0c0cc0f32003f40cfd000cbc03e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 760779267
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3c304fcc100f04fccc00000f0003c3300001
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc333e0c0cfc03e033f4003203ccbc33e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1986379287
noncomputable def c497tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba00455d30076811574c6ada0455d320b6811574c82da0001081ae800004200000000040007680004086ada00010820e80000420
noncomputable def c497tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159d667400022b320100013acc804000011599d6ba159d5d320e8567574c01db59d5d31ab6d67574c82db59d5d300000002201
noncomputable def c497tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261301417804) c497tlll c497tllr
noncomputable def c497tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0022ad60b6d6759ad6ba159d66b60e856759ad83a004566b4076d6759ad6ada04566b60b681159ad6ba004566b5ab6d6759ad
noncomputable def c497tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5ceb3ab574168acead4003ceb3ab53b573acead4ed5a2b3ab55b560022ad5d058008ab5000e8acead56d5a2b3ab5
noncomputable def c497tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383679669) c497tlrl c497tlrr
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810738605) c497tll c497tlr
noncomputable def c497trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x110e08ed74eb3b415b5d3aced05d074eb3b413b5c8aced056d722b3b413b5c0022d056d70008b41741c0022d05d0722b3b41
noncomputable def c497trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83a159d96e9ab6d6765ba82db59d96e9ae856765ba6ba004596ea0e801165ba01da04596e9ab681165ba82da04596e8076d6765ba
noncomputable def c497trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90588034) c497trll c497trlr
noncomputable def c497trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b5d3ace15d6d722b3857741c8ace15ced74eb38575b5c002215dd070008857000e8acda4c003ceb36933b5c002215ced722b3857
noncomputable def c497trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d05ceb36db74168acdb6ced5ceb36db5b573acdb6ced5a2b36db3b560021b6d6d580086db74160021b6d6d5a2b36db
noncomputable def c497trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994826397783) c497trrl c497trrr
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533971) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994423745205) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d408aceb3456600200010000), (unpackWindows 13 3 5 0x41d06ba0e8396d71dae82dad5b4076ba0b5b5676ac0038000), c497t⟩
theorem c497tlll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlll.values = true := by
  decide +kernel
theorem c497tllr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tllr.values = true := by
  decide +kernel
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261301417804) c497tlll c497tllr (by decide +kernel) c497tlll_closed c497tllr_closed
theorem c497tlrl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlrl.values = true := by
  decide +kernel
theorem c497tlrr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlrr.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383679669) c497tlrl c497tlrr (by decide +kernel) c497tlrl_closed c497tlrr_closed
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810738605) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trll.values = true := by
  decide +kernel
theorem c497trlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trlr.values = true := by
  decide +kernel
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90588034) c497trll c497trlr (by decide +kernel) c497trll_closed c497trlr_closed
theorem c497trrl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trrl.values = true := by
  decide +kernel
theorem c497trrr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trrr.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994826397783) c497trrl c497trrr (by decide +kernel) c497trrl_closed c497trrr_closed
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533971) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994423745205) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 4546379287
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x110e08f190b37d517c642cdf54632a0059bb500000566e765468002ca5000e002b314000000220101e205665722f8815995c01e201665700000000100a352000040007880005088be201665700002b37201
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c5eacde3adf178b378eb3c5eacde3adf19000aa677c64000a99cf19000aa673c5e2cde3ac003ab37893000e000a24c0038b378938be39be9f2a32a000068a8ca80001aa8078e6fa7ca951a000120cf190002a67
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107889538) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x56402cab37166e00280010000), (unpackWindows 10 3 5 0x232a3e323c6517c4078be2f3c5f2a340038000), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107889538) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part032
