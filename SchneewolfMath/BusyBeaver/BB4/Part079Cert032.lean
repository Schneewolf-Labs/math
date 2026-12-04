import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2414M : Machine 4 := unpackMachine4 18367047227
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c3c30031cc030c000030000c033c0
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f0ffc330fff0303c80fef00fcc3
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 18306255287
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303000d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 18306263287
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303000d
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 18306271287
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330ff00303c8003300c031003400c0000c003030032
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 18306279287
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc003c00fc0300c400d0000c0030300f2
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 18306295287
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303000d
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 18306303287
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303000d
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 18306311287
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330ff00303c8003300c031003400c0000c003030032
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 18306319287
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc003c00fc0300c400d0000c0030300f2
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 18306335287
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303003d
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 18306351287
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2c00fc0300c403d0000c003030c32
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 18306359287
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f000f003300c03100f400c0000c0030300f2
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 18306375287
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c300310cc40c00000c003c00c0c
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fff03c00fc03cc0f0c3
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 18306383287
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d0fc403df0f7c0c00c7c000000c0030300f1
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3f2c00fffd0ff4ffd03cbc03
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 18306391287
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303003d
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 18306399287
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23c3003100f4f000000c000c00c0c
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fc0c3f00f303fc0f0c3
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 18306247327
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0330300000030031
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 18306255347
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c4000303000d
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 18306263347
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c4000303000d
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 18306271347
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2300fc0300c400d000000c3030032
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 18306279347
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00c00d0000c0c00c40f2
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 18306295347
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c4000303000d
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 18306303347
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c4000303000d
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 18306311347
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2300fc0300c400d000000c3030032
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 18306319347
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00c00d0000c0c00c40f2
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 18306335347
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0310000c00303003d
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 18306351347
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c03d0000c0c00c4c32
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 18306359347
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c03f00c031000000c303003d
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 18306375347
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff0303cbc03f30c0310cc4c0c00000c03c3003d
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 18306383347
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f40f10fc7c0c0000c0c00c403d
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fcbc033ff7ffd03c8c3f
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 18306391347
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c4000303003d
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 18306399347
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0c3f00ff03f30c03100f4c0c00003003c300f2
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 18319047367
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00c0f20000c0c00c400e
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 18325447367
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f003bc0300c400030300f2
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 18328647367
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f003bc0300c400030300f2
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 18335047367
noncomputable def c2449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00c0f20000c0c00c400e
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2449t⟩
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  decide +kernel
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 18357447367
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff0300fbc03f30c0310cc4c0c00000c03c300f2
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 18367047367
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0c3f00ff03f30c03103c8c0c00003003c3003e
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 18306247387
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03f00c03f00c40f2000000c3030003
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 18306279427
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03c8003c00c0310037c000000c0030f0c0d
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 18306295427
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc00d30340f200f0c3c0000c00f000031
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 18306303427
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f2f00c0310003c0030f000d
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 18306319427
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c0f2000fc030034c3c00c7c000000c0000f0c0d
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 18306375427
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 18306383427
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf0f00310003c0030f03f1
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fcbc033ff7ffd03c8c3f
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 18306399427
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03cbc0330fc0310003c0030f0c3d
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 18325447447
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7c31fcc4cf10cf0f3c000030030f0031
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcc3ff0cc3f3f3bc0303c8cce0f3bf03
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 18335047447
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40f233c7cf13fc4031f0c433c0000c3c3cf3f31
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f0ffc330fff03330fc030f38fce0c0fcc3
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 18367047447
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30ffc3ff3ffcfe03c8cfe00c400030f3c3cf0c7c03
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 18306247527
noncomputable def c2463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc30cc40fc00c4c3c00003c03cf00f2
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2463t⟩
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  decide +kernel
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 18306263547
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c00d0000c3c00c40cd
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 18306295547
noncomputable def c2465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0310334c3c00003003cf00f2
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  decide +kernel
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 18306303547
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c3310334f3c0000c3c00c40f2
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 18306319547
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c0ff03f30c0cd03c8f3c0000c3c00c7c03
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 18306335547
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400030f00fd
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 18306359547
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400030f00fd
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 18306375547
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc303f40310cc4c3c00003c03cf00f2
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 18306383547
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd00c43f10000c3cf0f00fd
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f03c83f2f00fc3f
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 18306399547
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f0ff03f30ffc303c803103f4c3c00003003cf3c03
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 18325447567
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c03103c8c3c00003003cf00ce
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 18328647567
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c33103c8f3c0000c3c00c40ce
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 18335047567
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c0ff03f30c0f20338f3c0000c3c00c7c03
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 18357447567
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc303c80310cc4c3c00003c03cf00fe
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 18367047567
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f0ff03f30ffc303f803103c8c3c00003003cf3c03
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 18306247587
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f00c400030f00f2
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 18389455207
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc403130c730000030000c030c0
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330ffc033c340f2033bf03
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 18421455207
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c4331c3003c00003000cc033c0
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033c340f203fbf03
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 18389479207
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c0d3c34c31000030000c4f31
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fff03c00fc03cc0f0c3
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 18421479207
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8c0d3c340f230c433100003c000c4f31
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcf0ffc330ff0c3f00f303fc0fcc3
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 18370295227
noncomputable def c2483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c40000030c0d
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  decide +kernel
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 18370295247
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c40000030c0d
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 18370295267
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2300fc030034c0d000000c00c4032
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 18370295287
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00cc0d000000c00c40f2
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 18370295327
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c40000030c0d
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 18370295347
noncomputable def c2488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c40000030c0d
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2488t⟩
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  decide +kernel
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 18370295367
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2300fc030034c0d000000c00c4032
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 18370295387
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00cc0d000000c00c40f2
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 18370295427
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f2f00c0310000c0000f000d
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 18370295467
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00cc0d000003c00c4c32
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 18370295487
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c03f00c00d000003c00c4c0d
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 18370295527
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff0303cbc03f30c331303403c00000c000c4f0d
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 18370295547
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3c340f1fcf00313037c3c0cf003c000030030f0f3c
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f33ffc3ff30cc3f3cfc3f2f00fccd0334ccd03cbf03
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 18370295567
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400000f0c0d
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 18370295587
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0c3f00ff03f30cc0d3c34031000003c0cc40f2
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 18370303207
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc03003400000c4c0d
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 18373511207
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f003bc03303400000c40f2
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 18389511207
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f003bc03303400000c40f2
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 18421511207
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff0300fbc03f30cc0d3c3403100000c00cc40f2
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 18370319207
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03f00c03f30340f200000310034003
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 18370375227
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c031000000c0330c3d
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 18370375247
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ff00cf3d03cbf0330f433100f40cc00000c000c433d
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 18370375287
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3d0cf4f3d00c433100000c0033003d
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfccc3f00cf03fc0fcc3
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 18370375327
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cc3d3cf40cc000030000c40f2
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 18370375347
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cc3d3cf403100000cc0cc40f2
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 18370375367
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffcc330fff0303cbc03330cf3d30f433d00c400003000cc0cc4332
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 18370375387
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c0ff03f30cf3d03c803100000cc30f7c03
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 18370375427
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 18370375447
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400003f0c3d
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 18370375487
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400003f0c3d
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 18370375527
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc33cf433130f40fc00003c000c40f2
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 18370375547
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4f3dfcf4c3d0cc43f1f0f7ffc0ff0ffc33f00000f000fcf3f0031
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffff0ff03f30c3f2fff40f2f00cc3f
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 18370375587
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f0ff03f30ffc303c8c3d3cf403100000fc0cc7c03
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 18370383207
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd30f7c3d00000310fc40fd
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f03c83f2f00fc3f
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 18389591207
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cf3d03c8031000030030f40ce
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 18421591207
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc303c8c3d3cf403100003c00cc40fe
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 18370399207
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f30f400000c40f2
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 18437447327
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0e033bc0300c4c31000300000300f2
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 18437447527
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc433c00c4c3103030c00003000cc0003c
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffc0fcc330fc0ce03c8c0e3c3bc03
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 18453447227
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc0300c400000300f2
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 18453447247
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc0300c400000300f2
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 18453447267
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0e300fc0300c80f2000000c00c400e
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 18453447287
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fcc0e000cc0300c80f2000000c00c400e
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 18453447327
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc0300c400000300f2
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 18453447347
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc0300c400000300f2
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 18453447367
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0e300fc0300c80f2000000c00c400e
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 18453447387
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fcc0e000cc0300c80f2000000c00c400e
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 18453447447
noncomputable def c2530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ff00cf0e033bf0303c8c313cc403c000030000c4c0e
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2530t⟩
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  decide +kernel
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 18453447467
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ef00cc32000003c00c40f2
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 18453447487
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3038c03f00c0f2000003c00c400e
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 18453447527
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff033c3bc03f30c33103c803c00000c000c4c0e
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 18453447567
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc0300c400000f00f2
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 18453447587
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3f030fc03fc0ccc30c380f23038031000003c0cc8f0e
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 18456695207
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc03003400000c40f2
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 18456775207
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff033c3bc03f30c03d03c803100000c00cc4c0e
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 18469503207
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3ef00c00d0003c0000c4c0d
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 18469583207
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0fbc0303c83f230f8c3f
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 18485447227
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c031000000c03300f2
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 18485447267
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ff00c33e3cfbf0300f833103c80cc00000c000c4c3e
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 18485447287
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf803e30f833e00c433100000c003300f2
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfccc3f00cf03fc0fcc3
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 18485447327
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0f230f80cc000030000c4f3e
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 18485447347
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0f230f803100000cc0cc4f3e
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 18485447367
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffcc330fff033cfbc03330cc3e0cc80f200c400003000cc0cc433e
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 18485447387
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00c80f200f803100000c00330331
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fcf03300fc030c0ff03
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 18485447467
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f00f2
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 18485447487
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f00f2
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 18485447527
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc330f833103c80fc00003c000c4f3e
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 18485447567
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3e03c80310cc43f23ff3cfc0ff00fc00003c033f3ffc
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffff0ff03f30fffe0ff8ffef00cc3f
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 18485447587
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc80f230f803100000c003f0331
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f0ffc330ffcc3f00ff03330c3c3
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 18488695207
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0f230f803100003000334f3e
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 18488775207
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc330f80fd03c803100003c00cc4f3e
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 18683855207
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f203f8c0df0340f200c4c310003000f003c31
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 18687055207
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fefc03400f20c3f8f031fc0c7f00000003c000000c4f00d
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33fffc0fc30fffc0cc303f3c0fcf0ff
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 18626295247
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f33cbc0d03cbcf2c0c7c0c00c400c0003c003030c0d
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 18626295267
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034031c0c4c0dc030c0c0003c000033c0c
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30cfc3330fccf2c0c80f2c3cbcf2
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 18626295287
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0330c0fc00f230034f00d300cc300c000c73000000003000fc000000d
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 18626295327
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fcc0df0340f23033c0c0003c000030031
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 18626295347
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f3037c0d03cbc0c00c400c0003c00303000d
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 18626295387
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37c0c00c400c0000c00f000c0c
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc33f0340f200cfc33
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 18626295427
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc0d0034c0d03c8c3cf0f3c000000c0000f0031
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 18626295467
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc32f034c3203cbc3c00c403c0003c0030f0c0d
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 18626295487
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3ff0340f230cfc3c00c403c0003c0030f0c0d
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 18626295527
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf0c3cf0f00fcff03cc00f03f000003c00030003c
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff3fc37c0d3c34331fff003130340f2
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 18626295547
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d03c4c0dfcf033c3cf003130f3cc000f03000003c00fc03c3c
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfccfff0ffcf330fcf3ff0cc0f20fc8ccdfc340cdf337f33
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 18626295587
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc0f3f0ffc0d00c4c0d30f0000f00003cf0f00f2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 18626303207
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0340f2f0cc00d0003c0000c4c0d
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 18648711207
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3ff03800e3038c3300c8c0df0340310003c0000340f2
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 18683911207
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f83f200f8c3e3037c0d0003c0000c40f2
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 18687111207
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0f8f0330c0fcf00d00003f000000c400f2
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 18651943207
noncomputable def c2572tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc00f300fcc00fc0000000f000fc003fc00
noncomputable def c2572tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff03f3c03ff03fcc03c303f0c03f300f3c0
noncomputable def c2572tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261888) c2572tlll c2572tllr
noncomputable def c2572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc7f3f13ffc7fcf1fc3c4fcf13cfc7ff31fccc4ff31ff0c4f031fc0c4fc313ccc4f0f1
noncomputable def c2572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2572tll c2572tlr
noncomputable def c2572trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3380f0e0fc38030e003c80c0e0cc3800320fcf4ff3d0ccf4f03d0f0f4fc3d3ccf40c32
noncomputable def c2572trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcff330c0fcf3333f0cc33330fcccf0333ff3830333cf383cce3f33833ce0ff383c33
noncomputable def c2572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2572trl c2572trr
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2572t⟩
theorem c2572tlll_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tlll.values = true := by
  decide +kernel
theorem c2572tllr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tllr.values = true := by
  decide +kernel
theorem c2572tll_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261888) c2572tlll c2572tllr (by decide +kernel) c2572tlll_closed c2572tllr_closed
theorem c2572tlr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tlr.values = true := by
  decide +kernel
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2572tll c2572tlr (by decide +kernel) c2572tll_closed c2572tlr_closed
theorem c2572trl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572trl.values = true := by
  decide +kernel
theorem c2572trr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572trr.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2572trl c2572trr (by decide +kernel) c2572trl_closed c2572trr_closed
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 18680743207
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffcfef0cc0f23ff7ffd33fbcfdf0f4cfdf0c4000f00003130f43fd
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 18683943207
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f80f20fc8cfef0c4c3d0003c0000c7c3d
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f3ffbffef0cfc3f
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 18687143207
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3d03cbc310003c0000c4c3d
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0ccc3ff0ffcff
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 18626375227
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c330cccf33300c0003c0000300cc
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cbc3330ff0f230f7c3d03c8cf2
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 18626375247
noncomputable def c2577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc300c00003c00fc00cc0
noncomputable def c2577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f4331f330031c0c7331
noncomputable def c2577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2577tll c2577tlr
noncomputable def c2577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203c8cf2f3c8f3df0f433dccf7f3d
noncomputable def c2577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcf3ffcfcc3ff0cff33f3cfc3f
noncomputable def c2577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2577trl c2577trr
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577tll_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tll.values = true := by
  decide +kernel
theorem c2577tlr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tlr.values = true := by
  decide +kernel
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2577tll c2577tlr (by decide +kernel) c2577tll_closed c2577tlr_closed
theorem c2577trl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577trl.values = true := by
  decide +kernel
theorem c2577trr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577trr.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2577trl c2577trr (by decide +kernel) c2577trl_closed c2577trr_closed
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 18626375287
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc33c3c8cf2f3cbc33
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 18626375327
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300ccf03030c3c33cc000303000003c00fc00c0c
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff0cff33f3ccf3dfcf4c3df330031f0f40f2
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 18626375347
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc00c7f0c0330ccc0303cc00003c00fc03c0c
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc33fccfcf33cf7f3d30f7c3d0cf40f2
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 18626375387
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3df3300cc3330031f030cc0f303f000003c000303f0c
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf330fc33ffccfc330ccff3d0cf4f3d03c8cf3
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 18626375427
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 18626375447
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fcc3df0f40f233f3cfc0003c0003f0031
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 18626375487
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0f40f2f0cfcfc00c40fc0003c0033f0c3d
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 18626375527
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcfcf00fcf3f03c0ff03f000003c00f303c3c
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffccf3dfcf4c3d00c4331f0f40f2
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 18626375547
noncomputable def c2586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fcf3003c00003c00fc03fc0
noncomputable def c2586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0fc4c3df0f40310ff0ffcfff0331
noncomputable def c2586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2586tll c2586tlr
noncomputable def c2586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3303c83f2f0ccffd33f7cfd0ff7ffd
noncomputable def c2586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2586trl c2586trr
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586tll_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tll.values = true := by
  decide +kernel
theorem c2586tlr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tlr.values = true := by
  decide +kernel
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2586tll c2586tlr (by decide +kernel) c2586tll_closed c2586tlr_closed
theorem c2586trl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586trl.values = true := by
  decide +kernel
theorem c2586trr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586trr.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2586trl c2586trr (by decide +kernel) c2586trl_closed c2586trr_closed
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 18626375587
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c4c3df0f4cfc0003c0003f3cfc
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccc3ff0ffcff
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 18626383207
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3ffff40f20fcbc3f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 18680791207
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc80fe3ff7ffd03c8c3df0f40310003c000fc43fd
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 18683991207
noncomputable def c2590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83f203f8cfe30f7c3d0003c0000c40f2
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f3ffbffef0cfc3f
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2590t⟩
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 18687191207
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc30fe3c3fbf0fe3c0f7f03d00003f000000c400f2
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0ff0c0fcf03ffc0fff0ff
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 18626399207
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d03c80310003c0030f7c33
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 18693447547
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf1f0c4cf10fc43fccff00fc000303cc3f0031
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcfceff3bcce0fc8cce0f3bc33
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 18709447227
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc7f3310fcc7fc31fc0c40c310ccc43f0c33f00330c33300000000c00c0c030f000031
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3fccc303f3f0ccffce3c0ccf3333f338f0ce0333bfff1ff3c7f3f1003c8f3ce
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 18709447247
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c40f1c3c7f0c000030c3c30031
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcce3fcbff2333bc33
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 18709447267
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4031c0c4f0c000030ccc33f0c
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fcccec3c8cf2f3cbcce
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 18709447327
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c7f3f1fccc7ff31fc3c40031fc0c4330c000000c0c0fc33fc31
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcfc333ccccff333cf38ffce003c8f0ce3f338f033
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 18709447367
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1ffcc7f0f1ff3c7f031ff0c43f0c00000330c000c7f331
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcfc333ccccff333cf38ffce03038f0ce3f338f033
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 18709447387
noncomputable def c2599tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc31000c7f031030c40f0c0000003000cc303f0c
noncomputable def c2599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f13f3c7fcf13cfc4f0f1fccc43f31ffcc7f0f1
noncomputable def c2599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2599tll c2599tlr
noncomputable def c2599trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffce0cf38f3ce0ff380ccefffc400f23c338fcce
noncomputable def c2599trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3fccc303f030fcf333030ccfc330cccc3f33
noncomputable def c2599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2599trl c2599trr
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2599t⟩
theorem c2599tll_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tll.values = true := by
  decide +kernel
theorem c2599tlr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tlr.values = true := by
  decide +kernel
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2599tll c2599tlr (by decide +kernel) c2599tll_closed c2599tlr_closed
theorem c2599trl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599trl.values = true := by
  decide +kernel
theorem c2599trr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599trr.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2599trl c2599trr (by decide +kernel) c2599trl_closed c2599trr_closed
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 18709447447
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f10cfc4f3f13c3c7fc31ffcc4fcf1fc0c43f3c000c4333c000000f0003cf00c31
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc3c3f3f0ccffce3c0ccff3303f38fcce0cf3800f23ffc7fff13c3383fce
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 18709447467
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff33bcf2333bc3303c8031f0c4f3c000033cfcf0cf2
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 18709447567
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1fcfc7ff31ff0c7f331fc3c40031fc0c4333c0000003000fcf00c31
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3f3f0ccf3333fcccf3ce3ff380cce003c8f0ce3f338f033
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 18712655207
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33000cc033300c0c000003c00000303c0c0
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc37f331fc03433313c0c7f03100cc4f331
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2603tll c2603tlr
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfcfcf30c0fcf0333f33bfcce3c3cc0cce3c33bf0ce033c8f30dfcc3400f20c3383cce
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 18712735207
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330fcccefcf40f2f33bc310cf7cc00000cc000c4f3d
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 18715847207
noncomputable def c2605tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff313c3c4f331fccc4ff31fc0c4fc310000000313c0c7fc31
noncomputable def c2605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30380032030c800f2fcfc4fff13f3c7fcf13cfc7fff1
noncomputable def c2605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2605tll c2605tlr
noncomputable def c2605trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff38fcce0cf38f3ce0c338f0ce0cc380f0e0fc383cce
noncomputable def c2605trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc3f333fccc303f3f0cc33330c0ccf0330f0ccf333
noncomputable def c2605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2605trl c2605trr
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2605t⟩
theorem c2605tll_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tll.values = true := by
  decide +kernel
theorem c2605tlr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tlr.values = true := by
  decide +kernel
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2605tll c2605tlr (by decide +kernel) c2605tll_closed c2605tlr_closed
theorem c2605trl_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605trl.values = true := by
  decide +kernel
theorem c2605trr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605trr.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2605trl c2605trr (by decide +kernel) c2605trl_closed c2605trr_closed
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 18719055207
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33bf00d003c830ce3c0c7f03100003c000000c4f00d
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfff0f33c0cc30f33c3cc303f
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 18719135207
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcf3f0cccf330fcccef0f40f2f0c4000f00003130f7cce
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 18725447327
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc0f233fbcfef030031000000c3033c31
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 18741447227
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3fbc3330ffcf203cb0f233c8cfe
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 18741447287
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c7031f0c4fcc00003cccf33fcc
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ffc3f03ffcfe33cbcf233fbc33
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 18741447327
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7f031ff0c7ff310cf303fcc000000c0003c300031
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f0ccff330c0fcfffe003c8f0fe3f3f8f033
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 18741447467
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc0f233fbcfefff003100003fc3ff3c31
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 18741447487
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffcfef0cfc3f03c8031f0c4ffc00003fcfff0cfe
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 18741447587
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc00f23c3fbf0fefcff000310000033fc3cff3f031
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3fffc0fcf0fffc3fff3ff
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 18747847207
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f80f20000031f0c43f2
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffffbc3330fccff
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 18751047207
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cccfef3fbc31000003103c8c3f
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 18946247227
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2c3c8cf2f0cc031c0c4ccc000300cf3300f2
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 18946255247
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2c3c8cf2f0cf031c037ccc0000ccc00c40f2
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 18946295247
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc0340f2f0cc0310000c00333000d
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 18946319247
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34331003700d3330fcc00000c00330031
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff33f3ccc3f30cfc33c3340f200ccf33
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 18946375247
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00ccc00000c03300fcc
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc33c3f73fd03cbf33
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 18946399247
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4331c0f733d0f30fcc00003c03330031
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc3f33fcfff3fccccf3cff40f2f0cfcf3
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 18959047267
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30031cf33ccc0f30fccc3333c003330c000000c00f00ccc
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33b0ce0c3800ec03b30e33c80f2c3c8f310cc7331fcc7cf2
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff333cff3303cfcf30cccc33f0cf3cef3383ce00ccf33
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc33fccfcc3f00ff03ff0fff3f
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 18968647267
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83313cc40310000ccc3f30c31
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcf330ffc33cc380cec33bf33
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 18975047267
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03833103c800e3330fcc00000c00330031
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff33f3ccc3f30cfc33cc3b0ce00ccf33
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 19007047267
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e03f833103cb03e0f30fcc00003c03330031
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc3f33fcfff3fccccf30ffb3fef0cfcf3
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 18946247327
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc03103c8ccc000030c3f33c33
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 18946255347
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf30cc4fcc00c43c000000c0333030d
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 18946263347
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0dc3c430d3c340310000cccf3300f1
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330fc8ff2ffc8c3f
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 18946271347
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc3300c4000333030d
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 18946279347
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330ffcf3fccc0f30fcc0f20cc430d3f300000f00ccc00c7c33
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 18946295347
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc30d03c8fcc0000ccc00c7c33
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 18946303347
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc30d03c8fcc0000ccc00c7c33
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 18946311347
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83310c34fcc00000cc3330031
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff3330cfc333ccfcf3
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 18946319347
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc033f0cfcf30c340310cc4ccc00000c03f300f2
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 18946335347
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f0cc0310000cc0333033d
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 18946351347
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf203c8cf2f0cc33d3cf7ccc0000ccc00c7f3d
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 18946359347
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330ffcf3fccccf33fcc0f20cc433d3f3000033303cc00c7c33
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 18946375347
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff30cf40310cc4ccc00000c03f300f2
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 18946383347
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdfcf433d3cf40fd03c7fcc00c7ccc0000ccc3f303f1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffffcff33f3cc3f2fff40f2f0ccc3f
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 18946391347
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc33d03c8fcc0000ccc00c7c33
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 18946399347
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3f03cfc33fccfcf30cf40310cc4ccc00003c03f300f2
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 18959047367
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330ffcf3fccc0f30fcc30e0cc40f23f300000f00ccc00c7c33
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 18965447367
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc0f20c38fcc0000ccc00c7c33
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 18968647367
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc0f20c38fcc0000ccc00c7c33
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 18975047367
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc033f0cfcf303c80310cc4ccc00000c03f3030e
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 18997447367
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff303c80310cc4ccc00000c03f3033e
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 19007047367
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3f03cfc33fccfcf303c80310cc4ccc00003c03f3033e
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 18946247387
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300c433103c83cc00000c03330fcc
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcff3fccccf3f3cfff3
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 18946279427
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003c03f00cc00003c00fc03cc0
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340310cc4ffcfcf0cfcf3f3ffc
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2650tll c2650tlr
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fc3f3c3cfcf3cfcff33f0cf33303c830d3c37f0dc0cc0f3
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
