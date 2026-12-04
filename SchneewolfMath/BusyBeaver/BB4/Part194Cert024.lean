import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c2420M : Machine 4 := unpackMachine4 3877239277
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f03fb0fe3fc83f2cfcbff2f3f70f133f4c3100c0c0c03c7032
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 3877239337
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fe3c03c30fdf00c803f2cc0333031000c0f030f003000f1
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 3877239377
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30c40f100c0c3030330f1
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0fec3f8c0fffc803e0fcb3f23fcb03e
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 3877239397
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303233f7cfd00c80f100c0c0c30c70f1
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03c0fecfc8ff2ffcb0fe
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 3877239437
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0fec3f8ff20fcb3f2ffcbcfdc3c4cfd30c4030f0c0c3c03c7032
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 3877239457
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c0c3cf0f3c31
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 3877239477
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f133f7cfd30c7c3100c0c3cf0f00f1
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 3877239537
noncomputable def c2427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc03f30fc33f0ff0ffc03f000c0c30cfc0c3c
noncomputable def c2427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f73f13fc7ff103c70f13ff3ffc30c43f1
noncomputable def c2427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2427tll c2427tlr
noncomputable def c2427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c0f83f2cfc8ff23ff7ffdf3f43fdcff7032
noncomputable def c2427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf3ffbffec3f83fecff8c0f
noncomputable def c2427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2427trl c2427trr
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2427t⟩
theorem c2427tll_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tll.values = true := by
  decide +kernel
theorem c2427tlr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tlr.values = true := by
  decide +kernel
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2427tll c2427tlr (by decide +kernel) c2427tll_closed c2427tlr_closed
theorem c2427trl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trl.values = true := by
  decide +kernel
theorem c2427trr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trr.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2427trl c2427trr (by decide +kernel) c2427trl_closed c2427trr_closed
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 3877239557
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c3c30c70f1
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0fe303fff20fcb3f23fc80fe
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 3877239577
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f03fb0fe3fc83f2cfcbff2f3f70f133f4c3100c0c3c03c7032
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 3877239597
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfd30c40f100c0c3030f30f1
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cf00f80fecfc8ff2ffcb0fe
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 3944439217
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cbcf130f4cfd03c70f100c303030c4cf1
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03f3fe3ffbffe03fb0fecfc8ff2ffc83fe
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 4584439217
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c3030c70f1
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0fef0cfff20fcb3f23fc80fe
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 3883639217
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcfdc0cbc3203c70f100c0c31f0c4cfd
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc3f8cfef3fbc3e3fcbff230f80fe
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 3886839217
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc3f8c0fffcb3f23fc80fec0c8cfdf3f40f100c0c31c3c43f2
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 3893239217
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f3cf3fc03200fcbc0fe003c430fd000c0f3f0cc0c43ffd
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 3896439217
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff73fd3ff7cfdffc4cfd0ff73f1f3c43f1c3c403030c40f133c4ff1
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f3ffbffe333c3fe03fb0feffc83f2cfc8ff2c0fb3fe
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 3899639217
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fbc0fffcb3f23fc80fec0c8cfdf3f40f100c0c31c3c43f2
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 5186039217
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f03f3f23fcbff233f7cfd00c00f1c3c43f2
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 5506039217
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcfd0fcb00303c40fd00c0c30f0c0cfd
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 5826039217
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0f3fc83f2cfcbff233f40fdc3f40f100c0c30c3c7cfd
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 5941239217
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003695000e5ade2d5aa4800028193920000a0400000032818eda02d6ea1aa900b5bb80000000060007680b5ba86eda02d6ea22a900b5bb8
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1d96b76e5dc765addb9771516b7cc93b765addb976dd96b76e53b545adf3276d516b7cc9db765ade2d4f1d96b78b5dc765ade2d4f1516b7cc9
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021554948277) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed50000483549c000120c078d6f9daa6ee35be76aa3b8d6f9daa01db5be76a9bb6d6f9daa3b540016a9b6d50005aa6549c0016a9a3b6d6f9daa
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ee202d557e3b680b555f01e202d557dbb880b555f3c54001655f71500059576aa40001c5e2a90000717db54001655dbb680b555f
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602831) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x16b7016a00140018000), (unpackWindows 19 3 5 0x1b8ecf1dedbb3b771549aa947716ee203c5527476d6eda03b77151e2adb5476a80038000), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021554948277) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602831) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 6152439217
noncomputable def c2442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f133c3cf000c00f0c3c00f1
noncomputable def c2442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c2442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2442tll c2442tlr
noncomputable def c2442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c033c0cc00fcf38fce3fcbff20f3bfce
noncomputable def c2442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c2442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2442trl c2442trr
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2442t⟩
theorem c2442tll_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tll.values = true := by
  decide +kernel
theorem c2442tlr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tlr.values = true := by
  decide +kernel
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2442tll c2442tlr (by decide +kernel) c2442tll_closed c2442tlr_closed
theorem c2442trl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442trl.values = true := by
  decide +kernel
theorem c2442trr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442trr.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2442trl c2442trr (by decide +kernel) c2442trl_closed c2442trr_closed
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 6155639217
noncomputable def c2443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f133c3cf000c00f0c3c0c31
noncomputable def c2443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcbffd00c83f20ff73fdffc4cfdf3f4ffd
noncomputable def c2443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2443tll c2443tlr
noncomputable def c2443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccfceff38033c3383ceffc800e033b3ce
noncomputable def c2443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03fc0f033fccf
noncomputable def c2443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2443trl c2443trr
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2443t⟩
theorem c2443tll_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tll.values = true := by
  decide +kernel
theorem c2443tlr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tlr.values = true := by
  decide +kernel
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2443tll c2443tlr (by decide +kernel) c2443tll_closed c2443tlr_closed
theorem c2443trl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443trl.values = true := by
  decide +kernel
theorem c2443trr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443trr.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2443trl c2443trr (by decide +kernel) c2443trl_closed c2443trr_closed
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 6158839217
noncomputable def c2444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2444tll c2444tlr
noncomputable def c2444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cfceffc83cecf3bfce
noncomputable def c2444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2444trl c2444trr
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2444t⟩
theorem c2444tll_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tll.values = true := by
  decide +kernel
theorem c2444tlr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tlr.values = true := by
  decide +kernel
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2444tll c2444tlr (by decide +kernel) c2444tll_closed c2444tlr_closed
theorem c2444trl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trl.values = true := by
  decide +kernel
theorem c2444trr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trr.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2444trl c2444trr (by decide +kernel) c2444trl_closed c2444trr_closed
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 6171639217
noncomputable def c2445tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2445tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1f0c4f31fcc70f1
noncomputable def c2445tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2445tlll c2445tllr
noncomputable def c2445tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323ff7ffd00c83fdffc4cfdf3f73fd
noncomputable def c2445tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8f32f0c8332cccbf32
noncomputable def c2445tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2445tlrl c2445tlrr
noncomputable def c2445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2445tll c2445tlr
noncomputable def c2445trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcecc38f0efc3bc0e003b00e303830e
noncomputable def c2445trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ff38033c0cf3ce333bcce0f38fce
noncomputable def c2445trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2445trll c2445trlr
noncomputable def c2445trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc03fc0f0c3f3f303cf0f30fcc00f
noncomputable def c2445trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2445trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c2445trrl c2445trrr
noncomputable def c2445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2445trl c2445trr
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2445t⟩
theorem c2445tlll_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tlll.values = true := by
  decide +kernel
theorem c2445tllr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tllr.values = true := by
  decide +kernel
theorem c2445tll_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2445tlll c2445tllr (by decide +kernel) c2445tlll_closed c2445tllr_closed
theorem c2445tlrl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tlrl.values = true := by
  decide +kernel
theorem c2445tlrr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tlrr.values = true := by
  decide +kernel
theorem c2445tlr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2445tlrl c2445tlrr (by decide +kernel) c2445tlrl_closed c2445tlrr_closed
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2445tll c2445tlr (by decide +kernel) c2445tll_closed c2445tlr_closed
theorem c2445trll_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trll.values = true := by
  decide +kernel
theorem c2445trlr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trlr.values = true := by
  decide +kernel
theorem c2445trl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2445trll c2445trlr (by decide +kernel) c2445trll_closed c2445trlr_closed
theorem c2445trrl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trrl.values = true := by
  decide +kernel
theorem c2445trrr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trrr.values = true := by
  decide +kernel
theorem c2445trr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c2445trrl c2445trrr (by decide +kernel) c2445trrl_closed c2445trrr_closed
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2445trl c2445trr (by decide +kernel) c2445trl_closed c2445trr_closed
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 6174839217
noncomputable def c2446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ab1bedf740ed50009de0c7e3bedf741bf8efb7dd08fe3bedf741aac6fb7dd0c7dbbedf741bf6efb7dd08fdbbedf7400006fb7dd0000000006000768009da801dbbedf740078efb7dd0
noncomputable def c2446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e204efaa5bf8813bea9c7da04efaa5bf6813bea98fda04efaa5587013bea9000fdbeda5400076fb281000e000da57f150009de0c3940027780f150009de00000000ca04076813bea9
noncomputable def c2446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4317784350176) c2446tlll c2446tllr
noncomputable def c2446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfc7fdbee31558ff6fb8c5fb7fdbee314003f6fb8c53b7fdbee314f1ff6fb8c5fc7fdbee2d7edff6fb8b53c7fdbee2d4003f6fb8b5c7e204efaa4003813b8b53b7fdbee2d558ff6fb8b5
noncomputable def c2446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8fdb7df7eab1f6df7dfaa01db7df7ea8000006538200017d94e09bf6df7dfaa3c7fdbedbd4edff6fb6f5fb7fdbedbd7f1576fbee1fb55dbefb84f1576fbee1563e04edbd7f1ff6fb6f5
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019374190305) c2446tlrl c2446tlrr
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2471889190569) c2446tll c2446tlr
noncomputable def c2446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b7e9df651bedfa77d9468ab09df7ee958fa77d9366ab09df7ee8003a77d9463c7e9df64d8edfa77d936fb7e9df64db1f8df7dfaa6fe37df7eaa3f8df7dfaa000e9df64dbf1fa77d936
noncomputable def c2446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b689df6f2feda277dbcb3c54000309fed50000c27c394000309c00a277dbcb01da000143dcac00004838ab0000120ced50000483fc7e9df651958fa77d9466ab0000120c0006fb2a1f
noncomputable def c2446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039289276742) c2446trll c2446trlr
noncomputable def c2446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e3bedd5bdbf8efb756f6fdbbedd5bc078800956f01dbbedd5be3f6efb756fc7da00255bcf15277dc5ffc549df717ced5277dc5ffc689df6f2d58a277dbcbfb549df717d587000956f
noncomputable def c2446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aac6fb2a7f8ab1beca9fe3f8efb2a7f01e3beca9fdbf8efb2a7fc7e3beca9fdbf6efb2a7f8fdbbeca9fe2ac013b777c7e3bedd5bdaac013b77701dbbeca9ff1f6efb2a7f
noncomputable def c2446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2472005039471) c2446trrl c2446trrr
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037812882379) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32446603178) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9df7b7d813bdf6e00240018000), (unpackWindows 23 3 5 0xac7ff1f9e3ffb7e76fe2ac3558c7e31fc5bf880f1561d8fb63f6b7ed01dbf8a8f1561cafb5476a80038000), c2446t⟩
theorem c2446tlll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlll.values = true := by
  decide +kernel
theorem c2446tllr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tllr.values = true := by
  decide +kernel
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4317784350176) c2446tlll c2446tllr (by decide +kernel) c2446tlll_closed c2446tllr_closed
theorem c2446tlrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrl.values = true := by
  decide +kernel
theorem c2446tlrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrr.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019374190305) c2446tlrl c2446tlrr (by decide +kernel) c2446tlrl_closed c2446tlrr_closed
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2471889190569) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trll.values = true := by
  decide +kernel
theorem c2446trlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trlr.values = true := by
  decide +kernel
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039289276742) c2446trll c2446trlr (by decide +kernel) c2446trll_closed c2446trlr_closed
theorem c2446trrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrl.values = true := by
  decide +kernel
theorem c2446trrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrr.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2472005039471) c2446trrl c2446trrr (by decide +kernel) c2446trrl_closed c2446trrr_closed
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037812882379) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32446603178) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 6184439217
noncomputable def c2447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2447tll c2447tlr
noncomputable def c2447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffeffc83fecffbffe
noncomputable def c2447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2447trl c2447trr
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2447t⟩
theorem c2447tll_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tll.values = true := by
  decide +kernel
theorem c2447tlr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tlr.values = true := by
  decide +kernel
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2447tll c2447tlr (by decide +kernel) c2447tll_closed c2447tlr_closed
theorem c2447trl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447trl.values = true := by
  decide +kernel
theorem c2447trr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447trr.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2447trl c2447trr (by decide +kernel) c2447trl_closed c2447trr_closed
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 6187639217
noncomputable def c2448tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f133c3cf000c00f0c3c3c31
noncomputable def c2448tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcbffdf0c83f20ff73fdffc4cfdf3f4ffd
noncomputable def c2448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2448tll c2448tlr
noncomputable def c2448trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff8033f3f83feffcbc3e33fb3fe
noncomputable def c2448trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03fc0f033fccf
noncomputable def c2448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2448trl c2448trr
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2448t⟩
theorem c2448tll_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tll.values = true := by
  decide +kernel
theorem c2448tlr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tlr.values = true := by
  decide +kernel
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2448tll c2448tlr (by decide +kernel) c2448tll_closed c2448tlr_closed
theorem c2448trl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448trl.values = true := by
  decide +kernel
theorem c2448trr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448trr.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2448trl c2448trr (by decide +kernel) c2448trl_closed c2448trr_closed
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 6190839217
noncomputable def c2449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2449tll c2449tlr
noncomputable def c2449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffeffc83fecffbffe
noncomputable def c2449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2449trl c2449trr
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tll_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tll.values = true := by
  decide +kernel
theorem c2449tlr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tlr.values = true := by
  decide +kernel
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2449tll c2449tlr (by decide +kernel) c2449tll_closed c2449tlr_closed
theorem c2449trl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449trl.values = true := by
  decide +kernel
theorem c2449trr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449trr.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2449trl c2449trr (by decide +kernel) c2449trl_closed c2449trr_closed
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 6200439217
noncomputable def c2450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2450tll c2450tlr
noncomputable def c2450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffeffc83fecffbffe
noncomputable def c2450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2450trl c2450trr
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2450t⟩
theorem c2450tll_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tll.values = true := by
  decide +kernel
theorem c2450tlr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tlr.values = true := by
  decide +kernel
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2450tll c2450tlr (by decide +kernel) c2450tll_closed c2450tlr_closed
theorem c2450trl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trl.values = true := by
  decide +kernel
theorem c2450trr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trr.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2450trl c2450trr (by decide +kernel) c2450trl_closed c2450trr_closed
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 6203639217
noncomputable def c2451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2451tll c2451tlr
noncomputable def c2451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffeffc83fecffbffe
noncomputable def c2451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2451trl c2451trr
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2451t⟩
theorem c2451tll_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tll.values = true := by
  decide +kernel
theorem c2451tlr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tlr.values = true := by
  decide +kernel
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2451tll c2451tlr (by decide +kernel) c2451tll_closed c2451tlr_closed
theorem c2451trl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451trl.values = true := by
  decide +kernel
theorem c2451trr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451trr.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2451trl c2451trr (by decide +kernel) c2451trl_closed c2451trr_closed
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 6206839217
noncomputable def c2452tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb7da04efaa40000003281000e000da56ce50009de0000000006000768009da8fb540027780f150009de0
noncomputable def c2452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe9df671814b277dfbab52c9df7ee8000006538201e204efaa4003813b8b5a5be04edbd696fa77d9b6
noncomputable def c2452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2845148692137) c2452tll c2452tlr
noncomputable def c2452trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c54000309fed50000c27b394000309c076800050f6ab0000120dcac00004838ab0000120c0006fb3a1f
noncomputable def c2452trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb52dbece9fed4b013b777052dbece9fc078800956fa5a89df6d3edf6800956fa59c00255bc14b013b777
noncomputable def c2452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725763919) c2452trl c2452trr
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019249427587) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x277d027600240018000), (unpackWindows 14 3 5 0x296fda96052d4b5000a00f1a59d6fb40769e2ab395f6a80038000), c2452t⟩
theorem c2452tll_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tll.values = true := by
  decide +kernel
theorem c2452tlr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tlr.values = true := by
  decide +kernel
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2845148692137) c2452tll c2452tlr (by decide +kernel) c2452tll_closed c2452tlr_closed
theorem c2452trl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452trl.values = true := by
  decide +kernel
theorem c2452trr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452trr.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725763919) c2452trl c2452trr (by decide +kernel) c2452trl_closed c2452trr_closed
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019249427587) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 7685239237
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef03ccf133f43f230300cc00c303000300f1
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 7688439237
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f43f20f380f133c400c00c303030300fd
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 7691639237
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cef03c00e00c83f203380f133c4c0c00c303030c4cfd
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 7694839237
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f033c3ce33f43f2f03cc0c03c433000c3030ccc0cf1
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 7701239237
noncomputable def c2457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0c0c3c3333000c30300cc30f0
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3f23fc4cfd3ff43ce
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2457t⟩
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 7707639237
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4f0c03c73f000c3030c3c0c0c
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f233f4ffd0cc83ce
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 7717239237
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7ccc03c70f13033c0c00c3030c030ccc
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3fe3ffbffe3fcbff2f3f43f2cfc83fe
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 7720439237
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f20ff80f100c30303030cf1
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 7723639237
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c7c0c00c30303033c31
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbcfe0fcbc3e33f83fe
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 7726839237
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0cc3c03f000c303003c33f0
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0fc83fe3fc4cfd3ff7c0f
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 7733239237
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13030f0c03c43f000c3030c3c33f0
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f23fc4cfd3ff43fe
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 7736439237
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4f0c03c73f000c3030c3c0c0c
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f23fc4cfd3ff43fe
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 7739639237
noncomputable def c2465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3f233f4ffd0ff8cf13c300f1cfc0030c0c30f03030ff1
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  decide +kernel
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 7938039257
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f703100c0c0cf0300f1
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cff2f3c83f2cfcbff2
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 8258039257
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f703103c7c0c00c000c3030031
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fcf233f40f233c83f2
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 8898039257
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f703103c70f10c30f0c00c0c0cf033f0c
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf0fc8ff2f3f4cf2f3cbff2
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 7685239277
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7c0c00c000c3030c31
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0cec338ff2c0c83f2cfcbff2
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 7691639277
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f4c3100c0c0cf0300f1
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0cec33bff20fcb3f23fc800e
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 7694839277
noncomputable def c2471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03000cc030c0cccc0f3000c30300cc3f30
noncomputable def c2471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd33f7cfd33c7cf13cc40f1c3c40fd
noncomputable def c2471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2471tll c2471tlr
noncomputable def c2471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf380cec3383cecfc8ff20ccb3320fcbff2
noncomputable def c2471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c3ff0f033fc0fff3800f303c30f
noncomputable def c2471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2471trl c2471trr
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tll_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tll.values = true := by
  decide +kernel
theorem c2471tlr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tlr.values = true := by
  decide +kernel
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2471tll c2471tlr (by decide +kernel) c2471tll_closed c2471tlr_closed
theorem c2471trl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trl.values = true := by
  decide +kernel
theorem c2471trr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trr.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2471trl c2471trr (by decide +kernel) c2471trl_closed c2471trr_closed
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 7701239277
noncomputable def c2472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1030303c0ccc0c43f30000c0333003cc0300c
noncomputable def c2472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc733f10ffc73cf1cc3c40cf10f3c433f1
noncomputable def c2472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2472tll c2472tlr
noncomputable def c2472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce03cc8cf3200fc80332033f43cfd300c8c332
noncomputable def c2472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cf30f0fc3cf00f30f380fce33f38330f
noncomputable def c2472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2472trl c2472trr
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2472t⟩
theorem c2472tll_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tll.values = true := by
  decide +kernel
theorem c2472tlr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tlr.values = true := by
  decide +kernel
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2472tll c2472tlr (by decide +kernel) c2472tll_closed c2472tlr_closed
theorem c2472trl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472trl.values = true := by
  decide +kernel
theorem c2472trr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472trr.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2472trl c2472trr (by decide +kernel) c2472trl_closed c2472trr_closed
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 7707639277
noncomputable def c2473tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1003c430f13c3c73031000c0300c0f0303f31
noncomputable def c2473tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f4fff10c3f43ff10cfc733f13cfc73ff1
noncomputable def c2473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2473tll c2473tlr
noncomputable def c2473trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c383f3200fc80f32030c803320ccc8cf32
noncomputable def c2473trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c3fce3c03c0fce0333803ce0cf38cfce
noncomputable def c2473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2473trl c2473trr
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2473t⟩
theorem c2473tll_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tll.values = true := by
  decide +kernel
theorem c2473tlr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tlr.values = true := by
  decide +kernel
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2473tll c2473tlr (by decide +kernel) c2473tll_closed c2473tlr_closed
theorem c2473trl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473trl.values = true := by
  decide +kernel
theorem c2473trr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473trr.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2473trl c2473trr (by decide +kernel) c2473trl_closed c2473trr_closed
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 7717239277
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0fec3f8ff20fcb3f2ffcbcfdc3c4cfd30c40303033c0c03c7032
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 7723639277
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0cb0f133f7cfd30c7c3100c0c0cf0300f1
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f0fe33fbcfe30fbc3ecfc8ff2ffc80fe
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 7726839277
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfd3033c0c00c000cc030c31
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03fb0fe303cff2c0c83f2cfcbff2
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 7733239277
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0cf3c03f203ff4c032303fb3031003c4300c000c033f003c3030fd
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 7739639277
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0fec3f8ff20fcb3f2ffcbcfdc3c4cfd30c40303033c0c03c7032
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 7746039297
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f03cff20fcb3f2ffcb0f133f7c0c00c0c0c03c7cfd
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 7938039297
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0fffcb3f23fc8003f3f70f133f7c0c00c0c0c03c43f2
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 8066039297
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0fc8003c00c0f103f400c00c0c303030cfd
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 8258039297
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00cc03003ccfd00c0c0c03c43f2
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 8386039297
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc030c0c00c0c300033c0c
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cf033303cff2f3f43f2cfcbff2
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 8706039297
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4f0c03c43f13fc0c0c00c0cf00fc030c
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccfc3cc3f30fcb03303cf3f3
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 8898039297
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333f4ffd0fc8f0c00c033030300f1
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3cff3c3cccf3cfcfc0f
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 7682039337
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f33f43f2303003000300f1
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 7810039357
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300fc03f3c8cfd33c83f230f40f100f7c0c00c0c0cc0c7c3d
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 7938039357
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f703d30f7c3d03c70f100c0c0cf03003d
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00cc03f00fff20fcb3f23fc8003
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 8066039357
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03c3f233f40f2300c0f100f4c0c00c000c00c4c3d
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 8130039357
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f2300c03d00c0c0c03c4cfd
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 8258039357
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c03003c03d00c0c0c03c4cfd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 8386039357
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f230cc0f100c3c30303003d
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 8578039357
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f33f43f230cc03d30f7c0c00c0c0c03c7c3d
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 8706039357
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf4cfd30f40f100f433d3f30ccc0f30f0c00c0c0c0330331
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cff3ffcff0f33ccf33fcccc3303c83f2f0cfcf3
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 8770039357
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f0fc8cfd03c8c3330f40f100f4c0c00c000c00c40fd
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 8898039357
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf30ccf33f03c03d33f4c0c00c033003c43f2
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 7685239377
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc800e03c40303030cfd
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 7691639377
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f200380ce03c4cfd00c0c0c30c4032
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 7701239377
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc800e03c40303030cfd
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 7707639377
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cf13fc4cfd30c4f3100c0c0c3c300f1
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c0ce0cc83f200383ce
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 7717239377
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00f80320fc80fe03f4c3103c400c00c0c303030cfd
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 7723639377
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe30f83f200fbc3e30c80f133f7c0c00c0c0cf0c7c32
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 7733239377
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c3f200fbf0f33f40f10fc4c0c00c00f03c30ffd
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 7736439377
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc803e03c40303030cfd
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 7682039397
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc800f03c40303030cfd
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 7682039437
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f33f43f230f0030f0c00f1
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 7685239457
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c70f130f3c3c00c003cc0f0c31
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc338ccef33bff20fcb3f23fc80ce
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 7691639457
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f133f7cfd30c7c3100c0c3cf0f00f1
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 7694839457
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303ccce0fc80ce003c0fdf0c40f130f003030c003c30c4cfd
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 7701239457
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf10cf0f3c00c033030f3c31
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf33383ce33f4ffd0fc8fce
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 7707639457
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff133f7cf103c4cf13fc7c313cc4f3c00c0c3c30c7f31
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3f3bc0ffc3c0ce33383f200c83320c383ce
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 7710839457
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffc3c3f2333bc0ffcc40f100c0c3cf0c4cfd
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 7717239457
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f233fbcfef0c40f100c0c3cf0f0cfd
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 7723639457
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0f0fcbc3e33f80f133f7c3c00c0c3cf0c7c32
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 7726839457
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f233f80f100c0c3cf0c4cfd
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 7733239457
noncomputable def c2516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f233fbc3100c0c3c0ff00f1
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2516t⟩
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  decide +kernel
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 7736439457
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13cf3c3100c0c3c0cf00f1
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf33f83fe0ff4ffd0fc8ffe
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 7739639457
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3fe0fc8cfe3ff8cfdf3c7ff1f0c403030f0f3c03c4ffd
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 7742839457
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4f3c00c033030f3c31
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3cffe3ff43f233fbc0f
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 7685239477
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7c3c00c303c30f3c31
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cccef338ff2f0c83f2cfcbff2
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 7691639477
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0cb0f133f7cfd30c7c3100c0c3cf0f00f1
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 7694839477
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0f3c3103c403c00c0c30f0c0c3c
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff33b00f303c3f2f3f4c32f0c8cce
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 7707639477
noncomputable def c2523tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7fc31fccc7ff310c0c7f031000c0303c0f0f03c31
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcbfff10c3f43cfd0cfc7f3f1fc3c43cf1ff3c43ff1
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2523tll c2523tlr
noncomputable def c2523trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3380c0e0cc383f0e03cc8ff323f0c803323ccc803f2
noncomputable def c2523trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3c03cfc0f3cc3c0fce3f33803ce3cf38ffce
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2523t⟩
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tll.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tlr.values = true := by
  decide +kernel
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trl.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trr.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 7710839477
noncomputable def c2524tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7fc31fccc7ff31030f03c3c000c00c300c0f3f031
noncomputable def c2524tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfd3ffc7fff10c3f4f3f1fc3c4fcf1ff3c7f3f1
noncomputable def c2524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2524tll c2524tlr
noncomputable def c2524trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce00fc8f0ce3f3383f323f0c833323ccc8ff32
noncomputable def c2524trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3cc3c0f0f0fc3cfc0f0ff38ffce3c03c330f
noncomputable def c2524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2524trl c2524trr
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2524t⟩
theorem c2524tll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tll.values = true := by
  decide +kernel
theorem c2524tlr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlr.values = true := by
  decide +kernel
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2524tll c2524tlr (by decide +kernel) c2524tll_closed c2524tlr_closed
theorem c2524trl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trl.values = true := by
  decide +kernel
theorem c2524trr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trr.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2524trl c2524trr (by decide +kernel) c2524trl_closed c2524trr_closed
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 7717239477
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03fc320fc8cfef0c40f100c0c3cf0f0cfd
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 7723639477
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0f0fcbc3e33f80f133f7c3c00c0c3cf0c7c32
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 7726839477
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03fc320fc8cfef0c40f100c0c3cf0f0cfd
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 7733239477
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0f0fc8cfdf0c8cfef0c4ffcfff3c3c00c0c3c0ff00f1
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 7739639477
noncomputable def c2529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c720000a0731c8000281000eb9da350f1cae768d4cc72b9da35000396768d43c7259da350f1c800e8d40000000060000380088b4cc72003a35331c96768d4
noncomputable def c2529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x135cce08000166b99e3c72b9aeb3731cae6bacd00000194e08f1c966bacdcc7259aeb3731c8005acd000e000da54f1c8005acd000e59aeb34003ae6bacd
noncomputable def c2529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2529tll c2529tlr
noncomputable def c2529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e335cf36a398cd73cdacc7335cd71807880b3cda8e6202cf36b31c80b35c6000f35cd71800380b35c601e2000328a3988000cba3c7202cd718f1ccd735c6
noncomputable def c2529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7acd73b2f8e6b35cecbe39a800071701ea02cecbe39a80b3b2f01e2b9ae79a398ae6b9e68e620016798078966b9e68e6259ae798076800040f
noncomputable def c2529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346495462) c2529trl c2529trr
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48675230) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135cc059ae6b2cd600140018000), (unpackWindows 6 3 5 0x331c9e398e6203c40038000), c2529t⟩
theorem c2529tll_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tll.values = true := by
  decide +kernel
theorem c2529tlr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tlr.values = true := by
  decide +kernel
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2529tll c2529tlr (by decide +kernel) c2529tll_closed c2529tlr_closed
theorem c2529trl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529trl.values = true := by
  decide +kernel
theorem c2529trr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529trr.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346495462) c2529trl c2529trr (by decide +kernel) c2529trl_closed c2529trr_closed
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48675230) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 7742839477
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f400f1ffcf3f0310c3f40f3c0fcf0f03c000c0303cfc0f0ff3c
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c03ff00f0cf3ff3f23c3f833f2fc0c803f23cfcbf0fe
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 7938039497
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00fc03ffcb3f23fc8003f3f70f133f7c3c00c0c3c03c43f2
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 8258039497
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc03f00c00f03c4cfd00c003c30f03f2
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 8898039497
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33fccccfd3ff43f20cf0f3c00c033030f00f1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03ff0ff3ccff3ffccccf
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 7682039537
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cffd0fcbf0f0fc40fc03c4c3c00c03f03cf0cfd
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 7682039557
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f2303c0f100c003c30f00fd
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 7691639577
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f200380ce03c4cfd00c0c3c30c4032
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 7694839577
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0ce003ccfd00c0c3c03c43f2
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 7701239577
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0fc80cef03c0f100c033030f0cfd
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 7707639577
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c3ce0fc80cef03cffd3fc4cfd03c403030f0f3c33c4332
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 7717239577
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc80fe03c403030f0cfd
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 7723639577
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0f03f8c3ef0f8cfef0c80f133f7c3c00c0c3cf0c43f2
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 7733239577
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c3f203fbf0f33f40f10fc4c3c00c03f03cf0ffd
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 7736439577
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fc80fefc3c3f133f4f3c00c0c3c03c4ffd
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 7739639577
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc80fe03c403030f0cfd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 7682039597
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0fcbc0ffc3c0f100c033030f0cfd
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 9032439217
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3dc0f4c3d03f4cf1f3c40f100c3030c3c403d
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fff38c03f00c3cecf38ff20fcb3f2ffc8fce
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 9035639217
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403230f7c3d33f70f133c4c3100c303003c7cf1
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0fcf38fceff380cec33bff2cfc8ff200383ce
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
