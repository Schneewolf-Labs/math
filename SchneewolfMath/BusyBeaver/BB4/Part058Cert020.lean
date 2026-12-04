import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2421M : Machine 4 := unpackMachine4 10305917267
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0f300f000000c00f003f00
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f4f0c303030ccc30031
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2421tll c2421tlr
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ccc3033c0c303cb0f2c30f33230c833200c833dccf4f3dc0c8f32
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 10305917287
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c00cf0000c303200cc800c30c0f4030c000c430c000000f00000030033d
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 10305917327
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc8031003030c3300000f003f00f300c3d
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 10305917347
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc8031003030c3300000f003f00f300c3d
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 10305917367
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0003030c3c03f000000c00f000cc0
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f32030c03230f433d3cf4c32
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 10305917387
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f30000c0c33f000003c000c00cc0
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003030c3320cf4f3d30c8f32
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 10305917427
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3303cc000f0f000000c00f003f00
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f32030cf3d00f4c3d0cf4c32
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 10305917527
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfcf0f3fc000f033c0f00cc0f303f000003c000300fc0
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf33c83323cc8ff23cf4c3d0cf40313ff3ffc0cc4c32
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 10305917587
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf32030cc320cf4f3d0cc803100f033c3300000f003f00f300c3d
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 10369917207
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c330c833d3cf433200f7cc000c7f000003c003300c3d
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 10440317207
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf7303d00cf4ccf1303c40cf10c0f4c0313f30000313c30000003c00030c00f30000f1
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf0330c330eccc3800cfcc03b33320c03803320c0cb30320ccc8030e
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 10446717207
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4003d0c0f430c00000030003c0000031
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c00c30330c030e0c0c80332000380003
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 10453117207
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c30e030cf3230c8332003833d00c4c3d3300000f003f00f300f3d
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 10456317207
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c30e030cf3230c8332003833d00c4c3d3300000f003f00f300f3d
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 10462717207
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e000c0c30cc8f323cf403230c800e
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 10469117207
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f833e030c3320cf4f3d30c8f32
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 10472317207
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf4303d3c3c7f0f13c0f40031fc0c7f00000000f0000c30030f1
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cffccf80cc30c33c033e0ccf8f03efc0c80332fc0f8f33e
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 10478717207
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cb333d300c8033d0c0f7303d0ccf400310f300fcc00c3000000cc000f0003c300c03d
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfcf30c0cc30f30c00cf0c30cc33ecc00cc03e0cccb333200cfb30c3
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 10497917207
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030c00f0c3c3323cf403230c8f32
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 10625917207
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c330c833d3cf433200c4cc0f3003000003c00fc00c3d
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 10689917267
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b0ab26c84cac16c9b213170ab26c84c5c2a29b2132b0a800284cac1629b2132b0a8a6c84cac16000a1300038053b38000f364ece17058000100000000004000558000100ac16000040170a800284c
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8560c9b26b40028a6c9d5856029b26b615800029ad2d6029b26b4b58326c9ad82e0000a6b4000327699d000a000a6b40005a68281016ac9da1300000002281000029da674b5800029ad
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24304379980) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82e0014eaca1580053ab285600001628002800058a82e00001628002ced3aa2000029b8e08b58326c9d58560c9b2754002b26c9d52d6029b27561580a6c9d582e0c9b2754000326e382
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c2b364d90eb0acd93643ac17364d90d70a8053643ac2a014d90c05acd93643ac16014d90c00000537170001364dc5cb584d935da8561364eac8b5800535da00013b4d00c05a8053643
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248496724658) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248426310101) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x327614ed3b4e6c9805364d829b00010000), (unpackWindows 9 3 5 0x56155c2a02d615816b082e1582c0028000), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24304379980) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248496724658) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248426310101) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 10689917327
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c0cf033f0c3303cc00003c00fc0000c
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc8cf2030cc3230f433d3cf4332
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 10689917347
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f033f0c00c4cc00003c00fc03cc0
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2030c3320cf4f3d30c8f32
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 10689917527
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cff03c3c33f3cc00f03f000003c003300fc0
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ccf20cc8f323fc833d3cf4331fff003130f4c32
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 10689917547
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc7cfcf0f3f3cfff3cc03f03f000003c003303fc0
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc8cfd0cf4f3d3ff4f32
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 10753917207
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0cc8f3d30c8f3230f7cc000c7f000003c00330033d
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 10817917207
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c303030cf3230c8332000c33d00c4c3d3300000f003f00f300f3d
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 10945917267
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000a6b60b800029ad00000008a05ad6800284c001229d21300000a7499d82da000a1300038053a384c16000a13170580001000000000040005580001006c1600004016d6800284c
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d680536c36b5a014db0d30580536c300013a4d20c000005371782da014db0d6d8000058a6b600001628002800058a6b60000a6b40000a6e38282e0000162809800535d2
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569810557357) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x14e8014c0010000), (unpackWindows 11 3 5 0xd6c16d841700260d6b56d6c16d4c1600240028000), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569810557357) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 10945917287
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000aab64d90002bb500000008a05af7800295c7bde000a5700000ab8a9d00122ae25500038055c404c9a000a551b2680001000000000040005580001007c9a00004024d7800295c
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef780577cb02640155b8e4d780577cb0000015605d32680577cb6bde015df2e4d9000068b6be40001a2c002800058a7be4000aed40000ab038200015c5520def9000068b
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853546834869) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x157001540010000), (unpackWindows 11 3 5 0xf7c9af949b20264f7bdaf7c9af4c9a00240028000), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853546834869) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 10945917327
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3000c3030cc00003c00fc03cc0
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc3230f433d3cf4332
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 10945917347
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c30cc00003c00fc03cc0
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc3230f433d3cf4332
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 10945917387
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c3c03f000000c00f000cc0
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3203cc00f00c8c3230f433d3cf4332
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 10945917427
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320cf4f3d0cc803130f0f3c3300000f003f00f300c3d
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 10945917527
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3f03cc00f03f000003c003303fc0
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf33c83323cc8ff23cf4c3d0cf40313ff3ffc0cc4c32
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 10945917547
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc3ff3fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c3323cc80f303f43fd30f433d3cf4c32
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 10945917587
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320cf4f3d0cc803130f0f3c3300000f003f00f300c3d
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 11009917207
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f3d30c8f3230f7cc000c7f000003c00330033d
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 11080317207
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d0c0f4c0f1333c7303d000c43cc03f30030c000000f0003c300c031
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cfccc380cf33033f3332cc03803320c0cb30320ccc8330e
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 11086717207
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb30320ccf7303d00cf7333d000c43cc03f30030c000000f0003c300303d
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cf033ccccf33033f330e300cf300e0cccb33320cc38c0f3
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 11096317207
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403100f4cc00003c00fc03cc0
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf323cf4c320cc8c0e
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 11102717207
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0e03cc00f0cc8f323cf403230c8c0e
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 11109117207
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03ccf3230c833230f833d00c4c3d3300000f003f00f300f3d
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 11112317207
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf4303d3c3c7f0f13c0f40031fc0c7f00000000f0000c30030f1
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cffccf80cf30c33c033e0ccf8f03efc0c80332fc0f8f33e
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 11118717207
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3323c0f83032fc0f4033dfc0c800310c0f7f00000000f0000c300f03d
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cffc3cc0cf30c33ff0330c3ccf33e00cf8333efccf8f0f3
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 11141117207
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df30003130f7f000003c000c00cc0
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c00e30c83323cc80f3
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 11147517207
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f0cc8f323cf403230c800e
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 11157117207
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c00e30c83323cc80f3
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 11160317207
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c00e30c83323cc80f3
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 11179517207
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c03e30c83323cc80f3
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 11265917247
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30f0cc3f33033cc0f30003c000000f0000c3000fc0
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f4033df0cf4c0fd03cc7c03d0ff30ffcc000c4303d
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcbcffd0c0c80332f0ff40ffdf33f403fd30ff4cffd
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf03fcc3ff33ffcc33f33c3cc0cf33f3ccf3f3
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 11265917327
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0cff0000cf033cc00f03f000003c003300fc0
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033ccf20cc8f323fc833d3cf4331ff3003130f4c32
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 11265917347
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccff03c0cfc33cc00f03f000003c003300fc0
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cf3233c8ff23cf4c320cc4c3d0cf4332
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 11265917527
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cff03c3c33f3cc00f03f000003c003300fc0
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033ccf20cc8f323fc833d3cf4331fff003130f4c32
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 11265917547
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00c7f3cff03c3cf3f3cc00f03f000003c003300fc0
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf203ccffd30c8f3d30f433d33f4332
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 11336317207
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf703d00c43f130f7cc03f03f000003c003303fc0
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3033ccf33f380f30fcc3323ccb3fdc3f43fd30c8cce
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 11352317207
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccce03cc3323cf4c323cc8c3d00c43f13300000f003f00f30033d
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 11368317207
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1000c7f0310c3c430c000000f000fc0003cc0
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4f03dfc0f403f10f3c4fcf1ff3c4303d
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2477tll c2477tlr
noncomputable def c2477trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8033e0ccf8f03e0c0cbf03200ccbf03e
noncomputable def c2477trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cffc33c00cf0c3f83cfe033cc30cf
noncomputable def c2477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c2477trl c2477trr
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477trl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477trl.values = true := by
  decide +kernel
theorem c2477trr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477trr.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c2477trl c2477trr (by decide +kernel) c2477trl_closed c2477trr_closed
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 11393917287
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d333003130f4cc00003c00fc03cc0
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3c3f230c83323cc80f3
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 11393917327
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc430c3330cc00003c00fc03cc0
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f203cc3320cf4f3d30c8f32
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 11393917347
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3f203cc3323cf4c323cc8c3d33300313300000f003f00f30033d
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 11393917387
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc033300313c03f000000c00f000cc0
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f203cc30f30c83320cf4f3d00c8f32
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 11393917527
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3cfcf3cfc3f03cc00f03f000003c003303fc0
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c3f23cc8cf23fc8f3d30c8c3d00c43310cf4332
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 11393917547
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc033f0ffc3303cc00003c00fc00fc0
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f203cc3f330c83320cf4f3d0ff4f32
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 11393917587
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc033f0ffc3303cc00003c00fc00fc0
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc80f3033c3320cf4f3d30c8f32
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 11457917207
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fc0ff00cc00003c00fc03cc0
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fcc3320cf4f3d30c8f32
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 11585917247
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc40031f00c40331f0300f00c00000f00000303f00c
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cf303fcc0c00cf0c3cbf0f2cc0f43032cc0c80303
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 11585917267
noncomputable def c2487tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c2487tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33c0c0c3300c3303cc00030c0c
noncomputable def c2487tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c2487tlll c2487tllr
noncomputable def c2487tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fc30031c0c7c31
noncomputable def c2487tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf7c3d00f703d30f433d
noncomputable def c2487tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2487tlrl c2487tlrr
noncomputable def c2487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2487tll c2487tlr
noncomputable def c2487trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8332c0c8c32f0cb332
noncomputable def c2487trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fc030c0f00333cbcf2000cc03
noncomputable def c2487trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2487trll c2487trlr
noncomputable def c2487trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03ccc3fc0c0c3c30fcc3
noncomputable def c2487trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333ff0f0c3f30f3c3c0cf
noncomputable def c2487trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2487trrl c2487trrr
noncomputable def c2487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2487trl c2487trr
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tlll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlll.values = true := by
  decide +kernel
theorem c2487tllr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tllr.values = true := by
  decide +kernel
theorem c2487tll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c2487tlll c2487tllr (by decide +kernel) c2487tlll_closed c2487tllr_closed
theorem c2487tlrl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlrl.values = true := by
  decide +kernel
theorem c2487tlrr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlrr.values = true := by
  decide +kernel
theorem c2487tlr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2487tlrl c2487tlrr (by decide +kernel) c2487tlrl_closed c2487tlrr_closed
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2487tll c2487tlr (by decide +kernel) c2487tll_closed c2487tlr_closed
theorem c2487trll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trll.values = true := by
  decide +kernel
theorem c2487trlr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trlr.values = true := by
  decide +kernel
theorem c2487trl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2487trll c2487trlr (by decide +kernel) c2487trll_closed c2487trlr_closed
theorem c2487trrl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trrl.values = true := by
  decide +kernel
theorem c2487trrr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trrr.values = true := by
  decide +kernel
theorem c2487trr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2487trrl c2487trrr (by decide +kernel) c2487trrl_closed c2487trrr_closed
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2487trl c2487trr (by decide +kernel) c2487trl_closed c2487trr_closed
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 11585917447
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x32d000029d40032dac1da9d46cd7d15755d406cd7dd5755d4000008ac1d6d400000800055d406cd7d00055d4000000000001006cd6700000100000ad000001000000883b55d40
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x65b31560e5e90000083adaca10000500002ab500019ac1daab5cb66b00002a9d0000000abaca10032dd560ed580000000002281065b3000005890000076abaca1
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3492167085400) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xab04030000076ab040300019000556ea0001983b556ea00019ac1d66ea000050000068acb66b00ab0ebacb66b00abaaf5cb66baeabaaf5cb66b00000382cb66baeab0eba
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xac1d68670032d00ab074f0032daeab074f0000083b55867065b3d575582f000191560eb370000000055817065b30005582f065b31575582f00019d560eb37
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2209154051) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 111823053448681) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xaeaba00abaac1daac1d6d57551575583b5500055aeab000ab0d560e1560e0000200000), (unpackWindows 6 4 5 0x19065b30032dcb66b0000500000), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3492167085400) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2209154051) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 3) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 111823053448681) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 11585917467
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323cf7f3d30f40310cc7c3df0f00c0f3003000003c00fc03f3c
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0030c0ccf23ccbf32f3c8c0f
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 11585917547
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f3f3ffc00c43c00003c000303c3c
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c303033ccf233f4ffd30c8ff2
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 11656317207
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0cc0e0c0cf0330f40f1c3c40310003c00c0c4c32
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 11659517207
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f100f703d00c70310000c00f0000f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cfcc0cf0330c8c0e0c0c0c3
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 11662717207
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3c0c0cf0c0cc0ec00f30330f40f1c3c40310003c00c0c4c32
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 11672317207
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cc32303830303c403d0003c0000c4c3d
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 11675517207
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf3038c32003830330f40f100f7c000000c0000c4032
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 11678717207
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc0e000c30303c4c3d0003c0000c4c32
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 11685117207
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8c3e0c0c0f10003c0000c4c3d
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 11688317207
noncomputable def c2498tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22bed1d4c38b6fb47530e22becdd4c388afb4c4f0e2dbed313c38b6fb37530e2dbe8053c388afb3c4f0e00568000100000000004022b380001008afa014f0e2dbecf13c38
noncomputable def c2498tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae2014d786db880535e1002d4c4f6e400b4dd4db9002d47536e400280029b50010014f6e5715800299d8ae200016251b88000589dc56000a67400b4f13db9
noncomputable def c2498tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2498tlll c2498tllr
noncomputable def c2498tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5789e27d7715e2789f55c5629e27d77158a789f505b629e27d6db8cdd45e18ae34751786db8d3135e1b6e33c4d7862b8d3135e18ae33751786db8d1d45e1
noncomputable def c2498tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc5629e233816d8a788cedc56000a33808d80028ce5c5629e233b7158000382000a0001a2816dba989f55c56ea627d7715ba989f55c560000e0971580028ce
noncomputable def c2498tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98216413685) c2498tlrl c2498tlrr
noncomputable def c2498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386071467489) c2498tll c2498tlr
noncomputable def c2498trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1715ba8eed2dc56ea3bb4b715e26eed205b629bbb49715e26eed205b789bbb4816dba988ce5c5629bbb49715ba988cedc5789e233816de2788cedc56ea6233b7158a6eed2
noncomputable def c2498trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46e34c4dcbedb8d31372f46e33c4dcbedb8cf1372f8ae34c4dcbd1b8805372fb6e2014dcbc0003a8eb23000029b900c00000537178ae2014dcbe2b8cf1372f
noncomputable def c2498trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98174562002) c2498trll c2498trlr
noncomputable def c2498trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc5789ba91c08de26ea47023629ba91c16d8a6ea475c5789ba91edb8d1d472f5c5629ba91e2b8d1d472f46e33751cbedb8cdd472f46e34751cbf7158a6ea47
noncomputable def c2498trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114751dbc00b51d476f002d4c4ddbc0044dd476f002d3751dbc000626eb5b0000ea3ad6c08dba8ea475c56ea3a91f715ba8ea4705b6ea3a91c00b4f1376f
noncomputable def c2498trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98216372807) c2498trrl c2498trrr
noncomputable def c2498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386070161199) c2498trl c2498trr
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586422581454) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a98c4f029e28ea4dd4a6273c4c029ba8ec4dc29b80010000), (unpackWindows 11 3 5 0xb6c08d8016b6e28dc62b8ee2b5c5600200028000), c2498t⟩
theorem c2498tlll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlll.values = true := by
  decide +kernel
theorem c2498tllr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tllr.values = true := by
  decide +kernel
theorem c2498tll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2498tlll c2498tllr (by decide +kernel) c2498tlll_closed c2498tllr_closed
theorem c2498tlrl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlrl.values = true := by
  decide +kernel
theorem c2498tlrr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlrr.values = true := by
  decide +kernel
theorem c2498tlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98216413685) c2498tlrl c2498tlrr (by decide +kernel) c2498tlrl_closed c2498tlrr_closed
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386071467489) c2498tll c2498tlr (by decide +kernel) c2498tll_closed c2498tlr_closed
theorem c2498trll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trll.values = true := by
  decide +kernel
theorem c2498trlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trlr.values = true := by
  decide +kernel
theorem c2498trl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98174562002) c2498trll c2498trlr (by decide +kernel) c2498trll_closed c2498trlr_closed
theorem c2498trrl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trrl.values = true := by
  decide +kernel
theorem c2498trrr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trrr.values = true := by
  decide +kernel
theorem c2498trr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98216372807) c2498trrl c2498trrr (by decide +kernel) c2498trrl_closed c2498trrr_closed
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386070161199) c2498trl c2498trr (by decide +kernel) c2498trl_closed c2498trr_closed
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586422581454) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 11694717207
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0f10c0f7c03100000f000000c400f1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cf3030033cf003cc0c8303ecc0f80303
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 11704317207
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033cc3230f830303c4c3d0003c0000c40fd
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 11710717207
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8c3e0c0c0f10003c0000c4c3d
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 11713917247
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0f0f20c0cf0330cb03130f4c0c0003c0000c40f2
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 11713917327
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c830330300310003c000030c3d
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 11713917427
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20c0c0310003c0030f0c3d
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 11713917527
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f23fc830330c80f200c433130f4cf2
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 11713917587
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20c0c0310003c0030f0c3d
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 11905917207
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303033cf3d30c8f32f3000310003c00fc00c3d
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 11969917207
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303033cf3d30c8f32f3000310003c00fc00c3d
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 12033917207
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc000c4f000000c00f003f00
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc8303030cc320cf4f3d00c8332
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 12225917267
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32fcf703230c833dccf4c3d00f703df0f4f3d
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccc0f3c3cc333ccccc3300cf033f0ccf33
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0f033f0cf0c3f30fc03cc0ff03cf0f
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 12225917467
noncomputable def c2511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c2511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c00c4c3d
noncomputable def c2511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2511tll c2511tlr
noncomputable def c2511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0330ccff3230cbc323ccbcf2
noncomputable def c2511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2511trl c2511trr
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tll_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tll.values = true := by
  decide +kernel
theorem c2511tlr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tlr.values = true := by
  decide +kernel
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2511tll c2511tlr (by decide +kernel) c2511tll_closed c2511tlr_closed
theorem c2511trl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trl.values = true := by
  decide +kernel
theorem c2511trr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trr.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2511trl c2511trr (by decide +kernel) c2511trl_closed c2511trr_closed
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 12296317207
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7f0f10c0f7c03100000f000000c430f1
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff3330033c0333cc0c8f00efc038f333
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 12312317207
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cbc0e0ccccf10003c0000c4c3d
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 12315517207
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f33038c32003bc0e30f4cf100f7c000000c0000c4032
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 12344317207
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cff3f8c32f0fbffe33f4ff130f40310003c0033c4ffd
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 12353917227
noncomputable def c2516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0330c0f3033000003000f003f00
noncomputable def c2516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f4f3100c4c31f0c7f31
noncomputable def c2516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2516tll c2516tlr
noncomputable def c2516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcf200cff3230cbc323cc8cf2
noncomputable def c2516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2516trl c2516trr
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tll_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tll.values = true := by
  decide +kernel
theorem c2516tlr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tlr.values = true := by
  decide +kernel
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2516tll c2516tlr (by decide +kernel) c2516tll_closed c2516tlr_closed
theorem c2516trl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516trl.values = true := by
  decide +kernel
theorem c2516trr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516trr.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2516trl c2516trr (by decide +kernel) c2516trl_closed c2516trr_closed
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 12353917247
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7f00c00000f0003c0300031
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff3330033c0333cc0c830f2fc3c8f333
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 12353917287
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8303dcc0f7f00c00000f0003c0300031
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033ff3330033c03330c3cbf0f2f00ccf333
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 12353917327
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033cc3d30c8cf23033c0c0003c000030031
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 12353917347
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8cf20ccc0310003c00f030c3d
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 12353917387
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf00cc333003cc3d30cbc0c0003c0000c4cf2
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 12353917427
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4c3230f7c3d3cf7c3cfcf3f000003c00f300031
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033cc0ff03c33333c8033003c30f
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 12353917447
noncomputable def c2523tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x13d1560ed58ecd7dd5755d400013d000029d40013dac1da9d4ecd7d00055d400000000000100ecd6700000100000ad00000100ecd7d15755d40
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4f66baeabaaf5027b3d560e5e900009ac1daaf54f66b00abaaf50000500002ab50000000002281027b3000005894f66b00002a9d027b31560e5e9
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1365084532056) c2523tll c2523tlr
noncomputable def c2523trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x83ad848300009ac1d6ee20000000ab04830000076ab84830000900055ec2000050000068a4f66b00ab0eba4f66baeab0eba0000983b55ee2
noncomputable def c2523trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d560eb770013d00ab074f0013daeab074f000091560eb77027b31575582f0000083b55c2700000ac1d6c27027b30005582f027b3d575582f
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 350231) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1396839328777090) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xaeaba00abaac1daac1d6d57551575583b5500055aeab000ab0d560e1560e0000200000), (unpackWindows 6 4 5 0x13d027b34f66b000090000500000), c2523t⟩
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tll.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tlr.values = true := by
  decide +kernel
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1365084532056) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523trl.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523trr.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 350231) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 3) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1396839328777090) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 12353917467
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f32fcf7c3d3cf4c3200c7c3cfcf3f000003c00f300c3d
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c03333cbcf20ccfc0f
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
