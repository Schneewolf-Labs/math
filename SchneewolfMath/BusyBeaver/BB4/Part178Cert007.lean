import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c426M : Machine 4 := unpackMachine4 16879477217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ec0c8c3ef00c3fd3ff7cf000c0cf003c7ffd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 239493237
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c00c00f10cff7c0320033003cc000c0f0f0000300fcc
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 239493357
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c00fc0320cfc83ff203cc400f1000c0f0f003f3033fd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 239493437
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc03ff3f0fc0cff0f3fcfc3c3f03c000c3f0303c3c0f0fc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c00cf3fdfcff7c0323c3f7f0fd3fff3fffc003c433fd
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 239493457
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00fc0320c0f800f1000c0f0f003ff033fd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 15599501217
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fd03ff7f0fd0cff4f3fd03fc7f03d000c0f0f0003c4f0fd
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0033c3fcf3ff0c0f833fe3fff7fffdf00c83ffe
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 5359509217
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc4c3f1003c700f100fc7c0f03c3c300f0000c000f0303c3f0f0
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032f00c8f3fdfcff40032fcfc433fd0cfc733f13cfc733fd
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffbfffef3ff83ffecfff80ffec3ff8f0fe0c3fb30fefc3f8cffe
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc0cf0cf3f33cf3c03ff00ff000cf003c003cc0cf
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 9199509217
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f103fc40c3d00fc0f3f0000c0f0f03f3c0fff0
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cbcf32003cbc0f2f00cbcc320fcf433fd0fff7c332
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00c0ffe0fff8f0030f0f80cfef0fcbcff20c0f833fe
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3cf3cf0ff3cf0cf3fc0c330f0fc3cfccf
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 11759509217
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd3ffc000f100fc40cf0000c000f03c3c0fcf0
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcbcf32f0fcbcc32000cbc032030c80f32
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033c00c0c033f00c0ffe0f0f830fe0f3f80003
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cff0f0cf3cfc0f0c03cf00f0f03c0f0f
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 18159509217
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc83fd3ff7ffd0fc00f100c0cf0f3c03f1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc0333f83fe3ffbc3f
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 21999509217
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7032f3f43fd3ff40f10fc7cf000c0cf00fc0cfd
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe30f8cfe0ffbc03
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 23279509217
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc83fd3ff7ffd0fc00f100c0cf0f3c03f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ffbc03
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 24559509217
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fb0323ff7ffd0fc80f10fc7cf000c0cf00fc03fd
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c330ffffe0ff8ffef00fc3f
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 2799517217
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fbc032300fb33fd30ff433fd300c803fdc03c4c03d3c3c000300c3c330f0003c703fd
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3c0fcfc3f3c30cf0ff0f3fc3cc33f0fc3cc30c0fc33c00f03fe30ffb30030c30ccfc3
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 10479517217
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc833fd0fff7c0323ffc000f1000c0f0f0033c003f1
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cff033c03cff0f0c3f83cfef3fc8303e0f0f8f003
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 15599517217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc303e3c00c33fd000c0f0f0003c7c032
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 16879517217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fbf3fdf00c8303e003c433fd000c0f0f0fc3c0f3fd
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcfffffc00cf0ff3cffbf3fe3c00ff0ff
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 23279517217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fb0323ff7ffd0fc80f10fc7cf000c0cf00fc03fd
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc030f0cffef3f83fefff8c3f
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1519685257
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3c703230c80f1c3c700c00c303000c4cf1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffef00cc0f0ffb3fef0f80fec3f8ffe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1519685457
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3c7032f0c80f1c3c703c00c303030c4cf1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffef00fc0f0ffb3fef0f8cfef3f8ffe
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 2799693217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf3ff83fecffbffef3cb03233cb0f100c00f1c034c3e
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 7919685337
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cbc3f23c3cbcf32f03cbccf2f30c800f1f00c8330c000c00c0c0fc33c332
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cf3033fc0cfccf3c00c33fe0fff8303ef3fc8fff20f0f8fc03
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 7919685397
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc8f3f2f33cbc0f23c3c8fcf2f0ccbc032f30c83f0c000c0330c003c7cf32
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cff030303cfccf3f00c3ffe3c00c3c3e3ffc8303e0cff8f303
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 7919685537
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cf3f33c33fe3c3c8303e3c00c00f103fc4333c000c003f0033f3c032
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 7919685597
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1bc88007ca2e37800022780558007ca2000b2ab963b9140000382000a000163b4de000089e0001570ca078de00f2adc0000000ca0400280f2adc000000006000004aae180d37803cab70ab40000382
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17c69e55d736f2e001e59dba69e55d735f1a001f92c0559e55e3b6e9a001f92c05b80079676f22000100cabe00f26d60156000100f4dd00f26d6d37803e6f1b8de00f9bc6e37403c9b580001e55717
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672111534) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e5501e52ab80038000), (unpackWindows 11 3 5 0x1c6f34de157ce375a6e9bc8af8d6e9a02ac0028000), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672111534) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 14319685237
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbcf1c0c80f100c3030f030cf1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcffe30fbc3e0ffbffe
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 14319685277
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00ccf2f3c80f100c3c0cc0c8c3e
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 14319685337
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff3ff8c3e0ffbffe33c80f1c0c8c0c00c000cf033cf2
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14319685377
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc0330f8cf2f3c80f100c3c0cc0cbc3e
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14319685497
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00ccf2f3c80f100c3c3cc0c8c3e
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14319685537
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ff3c3c8303e003c40ff1f00c833fe
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14319685597
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00ccf2f3c80f100c3c3cc0c8c3e
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 15599693217
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc0dc0c8cf100c303003c7cf1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcffe30fbc3e0ffbffe
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 20719685337
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cbc3f2f30cbcf323c3c83fcc003c40f0c000c00c300cf33c032
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3fc0cf0ff3f3fc3ffe3c00c3c3e3ffc8303e0cff8fc03
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 20719685397
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f803f1f00c8f0f20f33033cc000c00cf00c33000f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3fc0f3f3fcfcf0ff3c0fc033f0f3f833fe3c00cf33f
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 20719685537
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303233cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe30f8cfe0ffbc03
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 20719685597
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8c3ec0c80f10fc4cf23ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc030f0cffe33f83fefff8c3f
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 429493257
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c4330cccc3000f10c0303330cccc33030000c0303000cc3300c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33f30cc0030ccfb333e3c00f30020c0f80ccd00334c0cd33337303e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 429509257
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03333300c0300330000c03030cc0c03330
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334ccf100334c0f1ccc30c031003c40cf1
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf8303ecc0f8330233337300200c0b3302
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30c0cc33330cc0c33000cf0030030cf0c3
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 429957257
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc3e000cc02003700d30f8cf103c70f1f030030c0c0c0cc0c7cf1
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 429973257
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cccc0f30fcc3c3000c303030c0330
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ccc40f1c3c7f0c0c3330c3c33031
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c334ccdf33730d003700d0c340cd
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3e3308c3ef0fbf3e
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 429997257
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf0030c0f83002cc008000300034c031003c4300c000c0000c000c4c00d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 430061257
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03300803dc0f4c3e33c40f1c3c7c0c00c0c0cc0c7cf1
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 430069257
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c00c0cc2cc00830c20f30800f1300f4c031000c0300c00cc4033d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 430077257
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30f30020c0f8f003300c400f1000c0300c00c30c03d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 5550245257
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fc03003fc3e3008c3e000ccf103c70f1f030030c0c0c0cc0c7cf1
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 10670245257
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0c0f800033c00c00020c008c031000c0300c003c73002
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 11950245257
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00f0c00c303e0000cf0030c008c031003c4300c000c0000c000c73002
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 22190245257
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff0f8c0230fbc0333c40f1c3c7c0c00c0c0cc0c7cf1
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 23470245257
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc30b3c02003c73002ccc08c031330c4300c000c00c300f030c331
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f3cc0cc03f330fcf0033f00c303e0f30b3cc20f0f80303
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 24750245257
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc303e3c00c30c3300c400f1000c0300c00c333002
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 430613257
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03c3c4ccd30cb30cc0c4c0c00c3c300c300f1
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 430621257
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e318d0016748d22e0ad980038d0016601c63400598e348b800000000602d938000180000a0022cb0059c6348b8
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148d1c54000468e715000118d1c5400051ce281016748c6340059c6918d00000000ca04000468e281
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3a39b64002d231a4d000b1a469340028e31a4d016c00032840028e34735015a01c6934002c631a4d
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156000100c002c6349ba000b48d26e805680749ba2db20000e08002800058e000b1a3a6e80028e349ba
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24428103525) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 785039505949) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa46918d071a00748d2348c63188e3100e31a380018000), (unpackWindows 5 3 5 0x16d9016c02b40028000), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24428103525) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 785039505949) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 430629257
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3ccfbc0330f8ccd30c833e03c730cc0c4c0c00c3c300c330f1
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 431397257
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70ccc0c7c0c00c303030300cc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e000cc3233c7cf10034c3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 431413257
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0f800d33c7cf130c80f1c333031f030030c0c0c0c03330f1
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 431437257
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c0d003c7000d330c4c3cc300c4c33130330300c0f0300c30000c030300f0c0cccc
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30300c0cc3033300cc0033c00cfc030c0fb3332cc3cb30320033700cdcf0c83c3e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 431573257
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1ccc30c031003c4300ccc0303330000c00330cccc0330c
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c33f30c333ecccf8f003cc0c8303e303340ccd33337303e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 431589257
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd303c40cf1333c7330c300c7300c000c0300c0cc3000f1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c33f30c333ecccf8f003cccc8303ecc0c803320cccb303e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 431597257
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331300c4cc3100cc40c0c000c00c300c0303c0c
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303230f340fcd33f34cccd33cc400f13033403cd
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2cf3c833f2ccfcb30f2ccccb3f320c3c83cf2
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033cc0c0f030fc0cfc030c0f83c3e3c00c3303
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 11951685257
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e003c43032cc0c80031000c0000c0c030c031
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc00f0c03cf003303f800030c00c000f
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 24751685257
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3a16536cc400000000c5010000133031404015600001b2100001564c385000050002162c0000000000c000000653303000000194cc385000056537162c
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x558000745b8039b86165f4e1566e18597d38039b00055f660001594cc2c38039b02165f4e0055a16536dc4559b000007020001400002c38559b02165f4e
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 60151978801) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39b7c0861859c000501564c5b39b7c0021859d66df00086167005580015651ce6df00002157156440000547c014b8594dc3300002165330ec00058594cc5b
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1566e186165fc039b0218597f1566c086165fc039b8618597f0003a18594dbc01568616536f39b7e1861859d66df861861670003808594dbc039b0008597f
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394582975603047) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1421634177027) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x861840861000861859021640559000561653653300000), (unpackWindows 6 3 6 0x1566c039b00558000e000140000), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 60151978801) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394582975603047) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1421634177027) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 5551845257
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c0c00c30303033031
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c00330c8c3ef0fbc03
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 10671845257
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303200cc80cf1003c4c0f1333c4330cccc30300c000c00330cc030c031
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf0330cfcc33033f333e3c00f303ecccc8303e0ccf8f0c3
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 11951845257
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331300c4cc3100cc40c0c000c00c300c0303c0c
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2cfcc830f2cc3cb3c3233cc400f1cc0cb3332
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030f0f8f0033f00f3ff20cfcb33f20ffc8303e
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3cc0cf03c0c3f033fc0ccccf
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 23471845257
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1cfc30c031003c7300c000c00f300c0303f0c
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f83ff2cffcb33f233fc730320cfc80ff2
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0f3ffe3c00f33fe0c3fb30fe0cff83ffe
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff33ffcf0ff3ff0cf03f303fcf3ff
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 24751845257
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77ef1cb101693bc73a400700f1cb10001160ca0405a0000ca1001d3bc72c40028008a2c000b78ea8b00001e2c714000000006000005e2c180000178b1c500000003281
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000100dd9e800099f2d333fdfb180ecfff7ec62d33ffdfb180ec8277ec62d3209dfb18002de2c58e2d320000e08002800058e03b2001fb180eccff7ec6
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24292302057) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d9efffffdfa67bfffff7dd9ecffffdf767a09fff7e99e827ffdfa67b3ffff7c002fef1653767a004ff7c0007ef163b0157fbc74cc0004ef163b000a03c594e99e8013fdf
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b3fffefdcb4cffffbf72d3209fefdc0eccfffbf72d333ffefdc05a7ff78e703b2004efdc05a4ff78e7001c09de39c0074ff78e7001dffde39c0ec827fbf7
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159221991) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23034010931) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x7fff9ffe09ffffbcff704ee004ff78cef101e378b00038000), (unpackWindows 6 3 5 0xb4c81d9016800380028000), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24292302057) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159221991) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23034010931) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 429445277
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f00cc3ef3c7002f0f80f1c3c4c0c00c3030f030cf1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 429813277
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cc3ecc0b0c23cf80cd3c300f13cc003030c03303033002
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 429821277
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c0cc40f13cc0c0c00c0c300cc030c
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbc03fc0ccc2cc080c2c308c3e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 429829277
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cc3ecc0b0c23cfb00203c40cd303003030c0f303c30302
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 429837277
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0cf3ec308c3ef00f00203c40cd303003030c0f303c33302
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 429909277
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023c300f103f4f3000c0c300cc0c0c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3ec3083c2cf08f3e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 429917277
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023c300f103f4f3000c0c300cc0c0c
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0cf3ec30b3c230fbc03
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 429973277
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc033008002c00bc020034c3103c4c0c00c000c00c4c0d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 430245277
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e000cc0303c400200c000c3033002
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 430613277
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30c333e3c00cf0c3303c8ccf203334cccd300c8303e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 430621277
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c0c00c0c303030331
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf230fb032c3c40cdc334cf2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 430637277
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0cfcc030f0cc3c33c30000c33030030c33330
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd030303c0c003c73ff00cfc333f00ffc0300c
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32330c8033230cc8cfcd00f34c3cd03f34c032
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033cc0c0f030fc0cfc030c0f83c3e3c00c3303
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 430709277
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f4cccf3300f1c030c0c00c0c300033c0c
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03e30f8c03cfc8ff200cb0320fcbff2
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 430717277
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ae39b1701d782e78a24a5e0b9e28929780e78a24000a39e2891d780e78a24000ab9e2891d780006a240000b9b1c500028006a240000b9b060000000001802d2e000060214b8000180000039b1c529780006a24
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x74d8b9dd0168000e776f0a00039dd0000000ca04b4bcd8b84c852f362e1300004d83281852e000e1300eb800384c2d2e000e130b4bae6c5c0852e39b17000ebae6c5c0852eb9b17000ebcd8b84c
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776196244928) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a0073be2001c01ceec80073173bb275e0b9b12b9d780e6c4aea5e039b12ba9782e6c4ae01680002e680028e6c48e000ab9b1239d78000048ebc29362e774002800048ea5e0000123af0a0000b9a
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29783173653000ac5cd94dd78317365375e001cd94c000317363b000a01cd94e97800736530152c5cf0cc0548073c33bc1201cf0cc05480003030168c5cef8af0a3173be2bc120000c0ef04b173c33
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232500235234) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24240503261) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xc5cc039ae6c1cd9362c0018000), (unpackWindows 10 3 5 0x214b969703af785005a52f075e000380028000), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776196244928) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232500235234) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24240503261) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 431413277
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c300f10f34ff000c033033c0c0c
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3ec3cb3f230fbc03
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 431437277
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43cdc0c8c0c00c0cf03fc0f0c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30fc03cfc8c3e3cf8303
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 431517277
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c300f10ff4ff000c033033c0c0c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0cf3ec3cb3f230fbc03
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 5551685277
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cf1f3c7032f0300f100c303030330f1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03c03cccf3ffbffef0f83fecff8003
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 11951685277
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f233cb3f203c703200c0c0c3c33332
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ffc30c3cccff00ff033cf83fe000fcc3
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 14511685277
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc03f3cb03233cbc0c00c0c0c03c4c3e
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 24751685277
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb332c3c8cf23c300f100c03303033032
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffc333fc3fffc0fcc33cf83fef00c3c3
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 431845277
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032ccc80f20c30f0c00c033030300f1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fcc30f0cfc3f00ff03cfc8c3e3cf8cc3
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 428853297
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03c30fc033cfb003cc0c0cd3c300f13cc003030c03303030c3e
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 429181297
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7c0c3c33f0c3cc3f3000c0c30f0c0c0c
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370f1003700d3cc7f31f0c4331ccc40f1
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c08ccdf334c02fc340cd0c3730d3c370cd
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f303fc0f0c33cfb003330bcc230fbc03
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 429341297
noncomputable def c517tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c517tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7f0c00c730c3033c0c0c30f0c
noncomputable def c517tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c517tlll c517tllr
noncomputable def c517tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f31f0c4331ccc7f31
noncomputable def c517tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3730d3c37c0d003700d303430d
noncomputable def c517tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c517tlrl c517tlrr
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c517tll c517tlr
noncomputable def c517trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c02f008002c334ccdf337002
noncomputable def c517trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbcc200fb0c23c0bf020308cc2
noncomputable def c517trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c517trll c517trlr
noncomputable def c517trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cf3ef0f833eccfbf3e
noncomputable def c517trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff030c0f3033c0c0c3
noncomputable def c517trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c517trrl c517trrr
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tlll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlll.values = true := by
  decide +kernel
theorem c517tllr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tllr.values = true := by
  decide +kernel
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c517tlll c517tllr (by decide +kernel) c517tlll_closed c517tllr_closed
theorem c517tlrl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlrl.values = true := by
  decide +kernel
theorem c517tlrr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlrr.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c517tlrl c517tlrr (by decide +kernel) c517tlrl_closed c517tlrr_closed
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trll.values = true := by
  decide +kernel
theorem c517trlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trlr.values = true := by
  decide +kernel
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c517trll c517trlr (by decide +kernel) c517trll_closed c517trlr_closed
theorem c517trrl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trrl.values = true := by
  decide +kernel
theorem c517trrr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trrr.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c517trrl c517trrr (by decide +kernel) c517trrl_closed c517trrr_closed
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 429821297
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c0cc40f13cc0c0c00c0c300cc030c
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fc0c0c3c30fc0330f8f3ec00f303
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 430141297
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3308f0c0cc40f13cc0c0c00c0c300cc030c
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3f00f3030cf8f3ec00ff03
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 430621297
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4030d3c0300c3100cc4f3f03ffc0f030000c030303c3c0300c
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0033c00c30f20c0f8c0030ff3433320033430cd0cf343f32
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 430781297
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0c3c33f0c3cc3f3000c0c30f0c0c0c
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c37cf10cc7f3103c400d
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233c8c320334ccdf337c32
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3cc0ff03c30f003f0f8f3efcfbc03
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 430941297
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30f3000c0c30f0c3f30
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d0cc40f10037c0d
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efcc8cf2f3cbc323337ccd30c8f32
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc033cfbf3ec00f303
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 429189297
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030c08c3ec00c0f100c0c3030300cd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 429349297
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03000c03e30fb0030c080f1033400c00c0c3030300c2
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 429509297
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023c300f10334f3000c0c300cc0c0c
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c30f3033cfb003f00ff03
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 429829297
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03c30fc033cfb003cc0c30203c40cd303003030c0f303c30c3e
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
