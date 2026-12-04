import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c426M : Machine 4 := unpackMachine4 11811795217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 11939795217
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 12003795217
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f030803e000c0fd000800100c0c300304302
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 12067795217
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c200f800303f400200c0c300304302
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 12131795217
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 12259795217
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03f430200c0c3003040c2
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 12323795217
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c200f803303040fd00c0c303004302
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 12387795217
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c008c02f0080fdc3f40c100c0c30c304002
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cc33f0cc00f00f8033fc080c2c30b033
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 12451795217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00ccc33f0cc30203080c100c0c3003f403e
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 12643795217
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03f430200c0c3003040c2
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 12707795217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03f430200c0c3003040c2
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 12771795217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03c03f3000cc00f303fcc03020030800c1000c03030003f4003e
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 14115795217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0c080c200f80fd33f7c3000c0c300307cfd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 15395795217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0f8c3f00f83020308c3e33f40c103f7c3000c0c30f007cfd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 16675795217
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3003040fd
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0c200fbf020c0b3023c080c2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 18019795217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4cc1f3040fd33c3cf000c303030c00c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f0cf8f3e0c080c200fbf3e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 18083795217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd000b00203070c100c0c30c0040fd
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc30803ef00ff020c0b3023c080c2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 18147795217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3003040fd
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef00c0c2cc08f02fc0b0c2
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 18211795217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0fd0c0b0c100c0c3003040fd
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00c03efc080c2c308003
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 18403795217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0c200fbc0330f40fd00c0c300304302
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 18467795217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30f80c200fbc3ef3f40fd33f7c3000c0c300304302
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 18531795217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f030803ef00c0fd00c0c300304302
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 18659795217
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03e0c080c2f0cc0fd33f7c3000c0c300307cfd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 18723795217
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcc3e030803ef0fbcfd03f4cfdf00403030c3c300304302
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 18787795217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3f4002c00b0c100c0c3003040fd
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef0cc0c2cc08f02fc0b0c2
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 18851795217
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f030803ef0cc0fd00c0c300304302
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 19043795217
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f030803ef0cccfdf3f40c100c0c3003f4302
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 19171795217
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0fc30203080c100c0c3003f403e
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 20515795357
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fc0c0200c0800c200c0400c1000c030300033000fd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 20515795497
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c080c200f80c100c0c3003f00fd
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 21795795217
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0c200f80fd00c0c300304302
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 23075795257
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002c0040c100c0c3030330c1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fec3f80c20c0b3023c0b0c2
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 23075795457
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c103f4cfd30f3c3c00c0c30f0c3c01
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3e030803e30f80fe
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 24483795217
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e0f0cc3f03f430200c0c3003040c2
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 24611795217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e0f0cc3f03f430200c0c3003040c2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 24739795217
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc080cc1003f40ffd0cfc03ff0000c0303003cc000c1
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc00ff0cffc0fff00f0c0fc303308003e03cf8303f
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 24931795217
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3308003e00c080cfd03ff400c20030433f00ffc03c30000c030300fcc000fd
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff033fc3f3f003fc33ff0c0fc03c303f0c0c0303cf8000303c0c3c3f
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 25123795217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e00fcc3ffd00c0800c2003f430fd000c030300030433fd
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff0c0fcf03f003fc03ff
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 25251795217
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc33ff03ffc30ff0c0fc00ff00ffc03f300308003e003f400300c0c000c100c080ff3
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 25571795217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f003fc003e00fcc0ff3003f40302000c030300030400c2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 2595811297
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x618c0000c080000eb19190198000ea94c6300003023312000dd512e5000020100000000600cc48000180000c01d62c00000003201
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x625c000143d8970004b2a019801d53180030eb164a019800012392eb000061275980000c080000064302000158c8c080030003612
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076001891074) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 10 3 5 0x12eb312e75980330cc4d986618c63180030000), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076001891074) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 3875811297
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1463000030200003ac64640660003aa5318c0000c08cc4800375400000000600cc48000180000c01d62c00000003201
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625c000143c06600754c6000c3ac5928066000048e4b940000c080000064302000158c8c080030003612
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1967900328706) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312e01989728cc4b946518c63180030000), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1967900328706) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 7715811297
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbce8640670003ba50000000c804ce4814d85c3392a5361700000ef3a193392a529b00ce4800a6c033920529b0000300779b800000000600ce48000180000ca6de6e0ce4800385c
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c98014a5377260a5294ddc98000050f000c3bcdd4800336f3752726000294dc0030003712019c01dd3380005e74302019ca536e940000064302019c000123806729b74ce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27650218917) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa6dc03bb6f31de6a5340a6a94a029400280018000), (unpackWindows 4 3 5 0x19c67240030000), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27650218917) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 8995811297
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x341205299240680003ca5341200299240000f35b193412a53e59000000032010000fcd6c64d048003964000c01e6b0000329f9ac034360529ec0000000018034120000600d0d800a7b03436a529ec0d04814f964
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8264a5294fe099000a53f826405294fc0033f3585a01a0a7e53580030f3585a8264000143c068294cda6000c000e048068014cda600019ad8c08068014fced01a0a53f3b4000006430201a0000123806800794d6
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894604453449) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa7e403cbf351e6aa53c0a7a94a029400280018000), (unpackWindows 4 3 5 0x1a068240030000), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894604453449) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 10275811297
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x660c0000c080670003ba5318c0000c0b06300003023392000e170000000320100000000600ce48000180000c01de6e00000ef3a19
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c98000050f3392002990806700774ce000c3bcdd48003000371200000190c080005e74302019c0001239c960000c2a
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291711415042) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 9 3 5 0x2598019ce4b0ce4b306c18c63180030000), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291711415042) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14115811297
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xce4e5b96c04c1796e5b00ce480796c04c1601e5b0170580796c05c16000060000300779b800000000600ce480001804c16000060000365b79b8
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100003bce8657058f2d8644c16dcb6191705b72d8644c16000e19170580038643392000e170ce48f2d85c3392dcb61713058f2d864
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582131025600) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x64302000179d0c0a0b80f2dcad7260dcb72b60b8372dcad7260000f2b60b80003cad019c000ee940670f2dba5019cdcb6e95c980f2dcad
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c9865b95b782e196e56de0b8000058f726001e56de0b800795b7000c3bcdd4800336f3752000c000dc4806700774ce019d96dd339c98000058f
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648853134) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57621017) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32dc8079cb6e01ddb798ef36e5a3cb40018000), (unpackWindows 8 3 5 0x82e0e4c00672e0b4c1667240030000), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582131025600) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648853134) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57621017) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15395811297
noncomputable def c472tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x162d28cf8df582d84a33e37d6000060038df5858b60055b98d162d87d56e6340001a33e37d6162d80e32663458b60f8c998d0b629000015100000000000c00658b000003009a6a40000544162d856326634
noncomputable def c472tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb6268df266746269a37c999d189a6000266744962c05633d80b626000266749a698000999d189927d58df589a649f5637d6162d27d58df589a64a33e37d6000067d58df582d849f5637d60658b0158cf60
noncomputable def c472tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432737500061528) c472tllll c472tlllr
noncomputable def c472tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x269a68cf6e6742d898055b99d0b6268cf6e6746269800db99d269a60036e6746269a33db99d189a6563266749a69958c999d189a63e3266746269838c999d269a60e3266749a698f8c999d0b6260036e674
noncomputable def c472tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1258b0000d88c1962d58cf623125a55637d58049694f8df560065a55637d5801962c0003623065a50e37d5804969438df560189a67d56e6749a698055b99d0b6267d56e6749a699f55b99d065a53e37d580
noncomputable def c472tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432821056759412) c472tllrl c472tllrr
noncomputable def c472tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679114020382324) c472tlll c472tllr
noncomputable def c472tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xe37e01900000f8df806400000000c4012d83400001006699d000004019a67400002434b6260158cf986269805633e60658b8df5588c1962c00156231258b0005588c4962e37d5623269a60158cf98
noncomputable def c472tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189a63e37e0499a698f8df812562d83e37e0491962cf8df8125258b3e37e0492d898f8df812664965633e32d9a674056324f4b4965633e32d0065800038cb401965633e32d6125958cf8cb6699d7d58c93d
noncomputable def c472tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1446502425) c472tlrll c472tlrlr
noncomputable def c472tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1899d5637c9559a67558df2555899d3e37c9556267438df2556699d0e37c9559a674f8df255669a65637e0496267400002554b6265637e0494962d58df812562d85637e0496269958df8126699d00000955
noncomputable def c472tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb60d00055b8d6267400156e35899d5633db8d6267400036e36699d0000db8d9a67558cf6e36699d0158c97d2d835f56325f6699d8cf8c97d9a67400e325f4b60d8cf8c97d2d834056325f6699d7d58c97d
noncomputable def c472tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200166954551677) c472tlrrl c472tlrrr
noncomputable def c472tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111649121361993) c472tlrl c472tlrr
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 322755353630860) c472tll c472tlr
noncomputable def c472trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x162d8000563a56269800158e9589a65633d09958b6158cf4264b6265633d0999a69958cf4264b4968df563956125a37d58e56699d8df55b8d2d83637d56e35899d8df55b8d0065a37d58e5664968df56395
noncomputable def c472trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x264960158cb3e2d259f5632cf8b4960158cb3e9925a37e094b962d8000129366125805632cf801968df8252e2d25a37e094b8019600000b0e0000000c4180800008df80602000180003584984968df8252e
noncomputable def c472trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679111639262117) c472trlll c472trllr
noncomputable def c472trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1960038cb7e2d25800e32df989a6000129761962e37e04989258b8df812629a6980004a5da69925633d6421962e33d04988b6125633d64299259f5632cf962d25633d6426264958cf5909258b8cf41262
noncomputable def c472trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x184967d58cb7e99259f5632df801967d58cb7e6125805632dfa64960158cb7e2d259f5632dfa64968cf8cb7e0065805632df8b4968cf8cb7e9925800e32df801968cf8cb7e6125a33e32df8b4960158cb7e
noncomputable def c472trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427254760393598) c472trlrl c472trlrr
noncomputable def c472trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427256859642686) c472trll c472trlr
noncomputable def c472trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb6125637d6826264958df5a0800065637d68262648f8df5a0a69923e37d68258b4958df5a0800063e37d68258b48f8df5a0989920e37d68258b4838df5a08b6120e37d6829a64838df5a08b6123e37d682
noncomputable def c472trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189a60e37dd279a69838df749d89a600001d279a69a37e04a6962d800000d0f9a6980000749d62d88df8129a2d89a37e04a6989a68cf4129a58b6233d04a68b6268cf4129a9a69a33d04a6989a68df8129a
noncomputable def c472trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679027186062978) c472trrll c472trrlr
noncomputable def c472trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x162d80158cd3f58b61f56334fcb6267d58dd272d8980563749e69a60158dd279a699f563749e69a60038dd272d89a33e3749e69a65637dd279a698f8df749d89a65637dd272d89800e3749e69a68cf8dd27
noncomputable def c472trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189a68df55d6f9a69a37d575be69a600055d6f2d898001575bd89a600055d6f2d89a37d575be69a60000dd6f6269958cf75bd62d85637cd5758b6038df355d62d83e37cd5762698000375be69a65633dd6f
noncomputable def c472trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 390154829172055) c472trrrl c472trrrr
noncomputable def c472trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432822078135591) c472trrl c472trrr
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26008344194) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679072984554381) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x7d58c05638cf8c00e35637cf8df0e37e37d50005558cf0000c0000), (unpackWindows 16 3 6 0x9a69989a62d89962d89925984962d25801969a64989922d84962d24962c658b000180000), c472t⟩
theorem c472tllll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllll.values = true := by
  decide +kernel
theorem c472tlllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlllr.values = true := by
  decide +kernel
theorem c472tlll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432737500061528) c472tllll c472tlllr (by decide +kernel) c472tllll_closed c472tlllr_closed
theorem c472tllrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllrl.values = true := by
  decide +kernel
theorem c472tllrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllrr.values = true := by
  decide +kernel
theorem c472tllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432821056759412) c472tllrl c472tllrr (by decide +kernel) c472tllrl_closed c472tllrr_closed
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679114020382324) c472tlll c472tllr (by decide +kernel) c472tlll_closed c472tllr_closed
theorem c472tlrll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrll.values = true := by
  decide +kernel
theorem c472tlrlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrlr.values = true := by
  decide +kernel
theorem c472tlrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1446502425) c472tlrll c472tlrlr (by decide +kernel) c472tlrll_closed c472tlrlr_closed
theorem c472tlrrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrrl.values = true := by
  decide +kernel
theorem c472tlrrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrrr.values = true := by
  decide +kernel
theorem c472tlrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200166954551677) c472tlrrl c472tlrrr (by decide +kernel) c472tlrrl_closed c472tlrrr_closed
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111649121361993) c472tlrl c472tlrr (by decide +kernel) c472tlrl_closed c472tlrr_closed
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 322755353630860) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trlll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlll.values = true := by
  decide +kernel
theorem c472trllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trllr.values = true := by
  decide +kernel
theorem c472trll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679111639262117) c472trlll c472trllr (by decide +kernel) c472trlll_closed c472trllr_closed
theorem c472trlrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlrl.values = true := by
  decide +kernel
theorem c472trlrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlrr.values = true := by
  decide +kernel
theorem c472trlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427254760393598) c472trlrl c472trlrr (by decide +kernel) c472trlrl_closed c472trlrr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427256859642686) c472trll c472trlr (by decide +kernel) c472trll_closed c472trlr_closed
theorem c472trrll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrll.values = true := by
  decide +kernel
theorem c472trrlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrlr.values = true := by
  decide +kernel
theorem c472trrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679027186062978) c472trrll c472trrlr (by decide +kernel) c472trrll_closed c472trrlr_closed
theorem c472trrrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrrl.values = true := by
  decide +kernel
theorem c472trrrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrrr.values = true := by
  decide +kernel
theorem c472trrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 390154829172055) c472trrrl c472trrrr (by decide +kernel) c472trrrl_closed c472trrrr_closed
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432822078135591) c472trrl c472trrr (by decide +kernel) c472trrl_closed c472trrr_closed
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26008344194) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679072984554381) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 16675811297
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1663000030200003ac64640660003aa5318c0000c08cc4800375400000000600cc48000180000c01d62c00000003201
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625c000163c06600754c6000c3ac5928066000048e4b960000c080000064302000158c8c080030003612
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1972195296002) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312e0198972ccc4b966598c63180030000), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1972195296002) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 20515811297
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbce8640670003ba50000000c804ce4816d85c3392b5b61700000ef3a193392b5adb00ce4800b6c0339205adb0000300779b800000000600ce48000180000cb6de6e0ce4800385c
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c98016b5b77260b5ad6ddc98000058f000c3bcdd4800336f37527260002d6dc0030003712019c01dd3380005e74302019cb5b6e940000064302019c00012380672db74ce
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27650349989) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6dc03bb6f31de6b5b40b6ad6b02d6002c0018000), (unpackWindows 4 3 5 0x19c67240030000), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27650349989) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 21795811297
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x341205ad9240680003ca53412002d9240000f35b193412b5be59000000032010000fcd6c64d048003964000c01e6b000032df9ac0343605adec0000000018034120000600d0d800b7b03436b5adec0d04816f964
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8264b5ad6fe099000b5bf826405ad6fc0033f3585a01a0b7e53580030f3585a8264000163c0682d6cda6000c000e048068016cda600019ad8c08068016fced01a0b5bf3b4000006430201a0000123806800794d6
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894608782921) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7e403cbf351e6ab5bc0b7ad6b02d6002c0018000), (unpackWindows 4 3 5 0x1a068240030000), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894608782921) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 23075811297
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32cc800385c3392000e1712cc800385c000c01de6e12ccde779b0cb3379de6c00035e779b8cb3201de6c0ce480779b04b3201de6c12cc800018000000000600ce48000180cb320000600ce4de779b0
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19960ef3be56658000ef95c960ef3be5019d3bcee940670003ba5019c3bcee95c960003be500003bce8672cccef385c0000000c804ce4cef385c4b323bce1732cc8ef385c4b333bce1700004ef3a19
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 885986900060) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xce48eeb6424b32002d90b2cc800b642665979df2b99960077cae725979df2b8ce4800b642665800032b80030003712725800032b80005e7430266593bcef940000064302019c0001239c960077cae
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x726179dd73d9985e775cf726001dd73dc98000058f6660000163d99800775cf000c3bcdd4806700774ce019d79dd3392ccceeb642cb323bad908ce4ceeb642cb333bad9080034ef3752
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291861276226) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964493454309) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b80779de63bcc0018000), (unpackWindows 8 3 5 0xcb329664067332c725867240030000), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 885986900060) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291861276226) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964493454309) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 16675811397
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c0c3330fcc0fc33f000c0c3033c0ff0
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3fd000b00203f70fd0f073c13f043fd
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3c23f0803ec308cc2cc08f0203083c2
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3feccf80fec3fb3fe
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 2595811497
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x618c0000c080000eb19190198000ea94c6300003023312000df512f5000020100000000600cc48000180000c01d62c00000003201
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x625e000143d8978004b2a019801d53180030eb164a019800012392fb00006127d980000c080000064302000158c8c080030003612
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076001891074) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 10 3 5 0x12fb312f7d980330cc4d986618c63180030000), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076001891074) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 3875811497
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1463000030200003ac64640660003aa5318c0000c08cc480037d400000000600cc48000180000c01d62c00000003201
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625e000143c06600754c6000c3ac5928066000048e4bd40000c080000064302000158c8c080030003612
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2105339282178) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312f019897a8cc4bd46518c63180030000), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2105339282178) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 10275811497
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x377bbab8339a0077b21c9683bdea8725bdef7aa0003007bab8019ddeef291c968000ea800000000600ce48000180019c0eef291c96801dea8
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33920ef76d40007775b19019c000f694ce4801ddb53393def63b00000003201339bdef7b20ce480038ec33920ef63b00000f75b19
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886512017096) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67007b4d6019ddeed358ce4800a6c633920ea9b18ce4f7aa6c60001bad8c08067000048e3393def76d406777bddb500000190c080030003712
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7263def55dccecf7bd96f726200755ddc9883bd5777262000143ccec801d96f000dddd5d6806703b26e6019ddec9b98cec83bd96f
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821516122) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27652775349) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x77bd077a0077bdd807beeea3dd40018000), (unpackWindows 4 3 5 0x19c67240030000), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886512017096) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821516122) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27652775349) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15395811497
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf3cf00025f5c1922c045d3d5122cf00025f5c2cf3c00097d70f7e1000011100000000000c00648b000003002d58400004440000600375948
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb3d700000945000000003100400000dd65a1900648000374b4b54d0000040148b3c045d3df0b3cf01174f7c3cf3c045d3df0f7d700000401
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110548163286388) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb3df0001215e0064800002c3800060000d21248b54000484d800000031060248b5400117614b3df00045d853cf7c00117614000075968602
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3cf3c00115ddd22cf000457772cf3c00115ddcb3df000017270064800dd2d9800060dd6526a48b540000343cf3df00001727
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 268139103330654) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 268104743520581) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xdd0dd6400110000c0000), (unpackWindows 10 3 6 0x3cf7cb3df48b5401923cf3cb3cf48b3c648b000180000), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110548163286388) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 268139103330654) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 268104743520581) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 16675811497
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1663000030200003ac64640660003aa5318c0000c08cc480037d400000000600cc48000180000c01d62c00000003201
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625e000163c06600754c6000c3ac5928066000048e4bd60000c080000064302000158c8c080030003612
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2109634249474) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312f019897accc4bd66598c63180030000), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2109634249474) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 20515811497
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x670003ba53392000e370000000320100003bce86400300779b800000000600ce4800018033920065ad0ce4800b6c4
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x725a000339dc98800058f725a00032bc06700774ce000179d0c08067000048e000c000dc480030ef3752
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 4 3 5 0x19c67240030000), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 21795811497
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd9b6ae0ce4afb38b43393dece2d00032e6dab8019cbeb729006777adca400000000600ce48000180019c05b7290ce481738b4
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19c05cdb94ce4817d6c53392bef5b14ce4f7bd6c500003dd6c640670003da53392000e3b00000003201000136d6c64ce4800b6c5
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805812920) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd36d5d680672e6d4d6019dd9b5358067007b4d60001bad8c08067000048e019ddecdb9400000643020000dad8c080030003712
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c98f7bdecf7262002fb3dc98817decf7262bef7b3ccecafbd9b77262000163ccec800b9b733b205f66dccecf7bd9b7
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821516122) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27698869989) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3bdeafbd02fa01ec7bacdb5ef66becc0b9f66d5cda002c0018000), (unpackWindows 4 3 5 0x19c67240030000), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805812920) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821516122) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27698869989) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 16675811597
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33b201df790ce580038dc775a000e373bd680038dc765a0001233b96800048c00000000600ce58000180ce5a000060000300779b8
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc000dc480000064302000179d0c08067000058e019c000eeb5d9c8003bb5ef7201df790000000320100003bce867b9c8003bb5
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2052055334372) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19c01c72bccee80776ee777a01ddbbbbde80776eeef72000db1806700775ceee720001a98cec80036c67772000db180030ef3752
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde8efbee7019c3befb9ccee8efbee7777a3befb9ddde8071cb7777200272dfbdc8009cb733ba01c72dfbde8071cb7
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 888118746295) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034874975910) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 11 3 5 0x1def5dde99ddef72eee7b9cbb3933b203380030000), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2052055334372) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 888118746295) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034874975910) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 99819297
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30200c0b0302003f703c130f0700fd3030400c1c03043030000c300300c03003c1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc003003fb00fe000fb03c230f0b003e3030800c2c0308cf0203c0b0f020fc0803c2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 163819297
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x302c0008c002c03f4c3c1003f4000200f0400c1c0304300c000c03030c000703c1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8c003000fb03c230f0800fec03083f020030b0f0230c080f0233c0803c2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 227819297
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0b03020000800fdc03f70002c0f0700c100f04300c000c0303000304c3c1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fe3000c003ec0f08c3c2003f800c2c0308cf0203c0b0f020fc0803c2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129
