import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c408M : Machine 4 := unpackMachine4 718129477
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd00304333ccccf00cc10c0f03330cccc33030000c0303000cc3303c
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf3303cc0cf3300cf330e000cc00f300c38300ecc038fcc23c008f0c200038330e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 718609477
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103304333c3ccf3f33c00cc0303c000c03030fc0c3f03c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc000e00c380033fc0c8f0f23c337f0cd3c0cbf0f2
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 718769477
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc030e000ccf032300cbc032000380cc1fc00400c10c0f000300c0c00330cc00400cd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 718929477
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc000e3c0cbf03200c3800c1033040330000c030300c0f000cd
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 719569477
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb2a3f6ef32ecacddbbcc832a3f6ef32eca8007bcc000801fb6c20ca8007bcc832b376ef300086e6edb0002079bb6c195b9e6edb0832a0001630000000018023120000602f848000180bb2a000163195bee6edb0
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ecacddb75d0001376e1060cacddb75d832a001dcb40460003f25adf0000fc96eca800772d0000000c806b767b6eed4656e01fb782b763b6eed4add803bbb501063b6eed40419edbbb500000fdb811
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70331068116) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb3a3f6e6eaececddb9ba833a3f6e6eaece80079ba656e000307a0ce80079ba833b376e6e995580003820419edcddd6b767b737750418edcddd6eca8fdb75d041803cddd6b7600f3775add8edcddd4002000060e
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b760003afbadd9edceaec1060003afbadd8edceaeeb7600f3abb0418edceaec1067b73abbadf0000120d95b807e66e0118000120d95bee6e66e656e79b99b80086e6e66e002001f99b810600f3abb
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179393134) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253398062941) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1f87edcddbf6e6edcc079ee6e3cdc001c0018000), (unpackWindows 10 3 5 0x2b7c32b7bb2b065400856ec041802300020000), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70331068116) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179393134) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253398062941) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 716849497
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103304333c3ccf3f33c00cc0303c000c03030fc0c3f03c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff033003ccf0f300c3800333c337f0cd00038f033
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 3276849537
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330400fc0030403f0000c0303000cc0303c
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0033003cc030e0003400cd0003803ce
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4556849537
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0033003cc030e00334000e00f380cc1003f000c100fc000300c0c003300c0f00fc1
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 17356849537
noncomputable def c416tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ec78137ab00021aaeaaa20a78137ab000217aeaaa00086937aa8000801e2aa000862baaa8002174deaa1ec9800048c002004deaa1ec38000180000000006008a3800018082a600012300086137aa8
noncomputable def c416tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14f60009bcc7b1faaeaac01050009bcc7b1f8aeaac1ec7debaab0829f8aeaac20a7eabaab07b1e01e2ac1ec7e937ab0829e01e2ac1ec7e137ab07b1f74deac20a7e137ab0829fa4deac20a7debaab0
noncomputable def c416tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244083940016) c416tlll c416tllr
noncomputable def c416tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ec9e1374d47b2774dd3520a9e1374d47b2604dd3518f65749bcc82a604dd3520a9dd374d404155d26f314f60f09bcc63d83c26f318f626e9bcc04149ba6f314f626e9bcc04143c26f314f65749bcc
noncomputable def c416tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10526f5d3d53d8000f0758f60003c1d00003c56045ec9eaba4d40000000c8040450003c1d7b278ae9351ec9deba4d482a78ae9351ec980784d47b27a4dd3520a980784d482a77ae93520a9eaba4d4
noncomputable def c416tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244633392340) c416tlrl c416tlrr
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715302603724) c416tll c416tlr
noncomputable def c416trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a7dd37626829e04dd899ec78137626829e0001898000575584100080001439ec7800062663d95d574f41055755d3d53d95d574f54f60f15d3d63d89bd74f41050f15d3d63d83c574f400026f5841
noncomputable def c416trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x86137556002004dd5580085d37556829faae989a0a7e2ba6267b1f8ae9899ec7eaba626829f7ae989a0a780786267b1e01e189a0a7e937626829f84dd899ec7e1376267b1fa4dd899ec7deba626
noncomputable def c416trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115234919974) c416trll c416trlr
noncomputable def c416trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14f60f097df63d89ba5f7c1050f097df04149ba5f7d4f600097df63d80025f7d4f626e97df63d80000e0c045000038353d80000e0c00862ba556002001e15580085eba5560021aae955810500097df
noncomputable def c416trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x18f657559eb04155d567ad4f657559eb53d83c567ad8f626f59eb04143c567ad8f60f159eb04149bd67ad4f600039e363d8000e78d8f657497df04155d25f7d4f657497df0414000e78d4f626f59eb
noncomputable def c416trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715318331359) c416trrl c416trrr
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257810774) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440465509693) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6abac5757ae803c6937c26f74dc09bd7551e2a9bd6ba48f094dd200240018000), (unpackWindows 9 3 5 0x107b1f053d8f629ec041402280020000), c416t⟩
theorem c416tlll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlll.values = true := by
  decide +kernel
theorem c416tllr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tllr.values = true := by
  decide +kernel
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244083940016) c416tlll c416tllr (by decide +kernel) c416tlll_closed c416tllr_closed
theorem c416tlrl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlrl.values = true := by
  decide +kernel
theorem c416tlrr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlrr.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244633392340) c416tlrl c416tlrr (by decide +kernel) c416tlrl_closed c416tlrr_closed
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715302603724) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trll.values = true := by
  decide +kernel
theorem c416trlr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trlr.values = true := by
  decide +kernel
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115234919974) c416trll c416trlr (by decide +kernel) c416trll_closed c416trlr_closed
theorem c416trrl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trrl.values = true := by
  decide +kernel
theorem c416trrr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trrr.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715318331359) c416trrl c416trrr (by decide +kernel) c416trrl_closed c416trrr_closed
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257810774) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440465509693) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 716849557
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc0c3c3cf0f3000c0c300cc0cf0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc00e03040cd0f3430e
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1996849577
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30003c00ce00038030e000cc00c1033040330000c030300c0f000cd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 3276849597
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc0304c3c3cf0cfc3cc0cf000c0c300cc0ff0
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33303cc3f3003830e0c340cd0f34033
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 4556849597
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf00038030e000cc00c1033040330000c030300c0f000cd
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 16076849597
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc0304f3c30f033c33f0cf03fc033000c0c303cc003c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f300cc3330fccfcd0038ccd3c340cd0f3430e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 17356849597
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33334c0cd033340cc1cccf000c100337303ccccc0303c00cc000300c0c330300ccc0333c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccff303fc0cff333ccc0f3033cc00ff300cf330e000cc030e0c03b300e0cc3800f3
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 717017237
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000300c1
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 717017257
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cd00080c2000430100c0c3000300c1
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 717017277
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002030800e0c040c100c0c3000300cd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 717017297
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000300c1
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 717017337
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000300c1
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 717017357
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cd00080c2000430100c0c3000300c1
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 717017377
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002030800e0c040c100c0c3000300cd
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 717017397
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000300c1
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 717017437
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 717017457
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0c2003b00203370cd03080c1cc04f01300403030c003c0c070c1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 717017477
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030403c00c303030c0301
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380c203370cd300b0c2
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 717017557
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 717017577
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 717177217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cd00080c20c040c100c0c30000400d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 717337217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c200380c100c0c300c040cd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1997497217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 3277497217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 4557497217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 5837497217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 8397497217
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 9677497217
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 10957497217
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 12237497217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0c100c0c300c040cd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 14797497217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 16077497217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc00e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 17357497217
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc033c0cf0c230080c200380cd03070c1cc0403030c03013c070cd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 21197497217
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03380c10f040f000c0c300c040cd
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 22477497217
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 23757497217
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 717817237
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cc10c3040cc100307030130c0700c10c033033030cc03030000c0c03000cc00301
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3000cf030e30c3b00333003b00c20003b00cd0f30400cd00308030e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 717817257
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330430c10330400c1c0c04c301c0304c00130cc0300c00cc00030300c03030c0cc00301
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3c00cc00f330c38030ec0c3800330003800c2c030b00cd0f30400cdc0008c00e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 717817277
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00f300038c00200308030e033040301003040330000c030300c03000cd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 717817297
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc1ccc0400c100c04330cccc3033010c0303330cccc33030000c0303000cc3300c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf3303cc0cf3300cc030e000cc00f333308c0c203308cccd303340ccd00308000e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 717817337
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330fcc303030c3c30cf03fc033000c0c303cc000c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc33303083c203040cd0f3400e
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 717817357
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3010304fcc3c30ccc0004cf03fc033000c0c303cc0c0c
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc033003830e0ccc30203083cd0c340cd00083c2
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 717817377
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc0c04c0c3c30ccc3cc0cf000c0c300cc0ff0
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f0800e03343cd030830e
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 717817437
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ffc000430133f3cfcf0f0f3cfcf0ffc
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd3c37f0d3037c0d0c340cd
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f0800e0008302030830e
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 717817457
noncomputable def c460tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1439f00630b5c50e7c070c5d01439f0064d74050e7c07135d00e7cb000193100000000000c0043890000030050e7c00002c31439f00631740
noncomputable def c460tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5135da4e0000144d06938000050c5da4e0000040036938050e7c01932d71439f01c4cb5c39f2c001c4d80001431069380
noncomputable def c460tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355825185131356) c460tlll c460tllr
noncomputable def c460tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x39f2c000660c5439f0064d02d50e7c071340b5439f0063102d000000003100400000da4d4110043800038895439f01c3102d
noncomputable def c460tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x106935144e7cb00018c4d39f2c001c313400143178a0390001000e280e400143108a03900051342280e400144d78a039
noncomputable def c460tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 254859064842289) c460tlrl c460tlrr
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 254859064378369) c460tll c460tlr
noncomputable def c460trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1f2c40000060201439c31789f4050e1935e27d01439c4d789f4050e7134227d01438631089f4050e70c4227d0143864d089f4050e18c5e27d
noncomputable def c460trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48000036a2800144d768e4e7cb60000071c800144d068e4e7cb6000007068001400368e4e00050c41a3938001431768e4e
noncomputable def c460trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179872782) c460trll c460trlr
noncomputable def c460trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4380000240c05201935da8a01481c4d76a28052018c5da8a01481c3106a28052019341a8a01481c4d06a28052070c5da8a
noncomputable def c460trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1439c4d77dac050e70c5df6b0143864d77dac050e71341f6b0143863107dac050e70c41f6b0143864d07dac050e18c5df6b
noncomputable def c460trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5557687738219) c460trrl c460trrr
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5635412597386) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1571083345) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x1c4d768c5da4d068c41a00369c4d71935dc31718c5c07130064dc4d019341c31018c40070c0063000060000c0000), (unpackWindows 7 3 6 0x1439f00050050e00438e7cb000100000), c460t⟩
theorem c460tlll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlll.values = true := by
  decide +kernel
theorem c460tllr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tllr.values = true := by
  decide +kernel
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355825185131356) c460tlll c460tllr (by decide +kernel) c460tlll_closed c460tllr_closed
theorem c460tlrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrl.values = true := by
  decide +kernel
theorem c460tlrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrr.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 254859064842289) c460tlrl c460tlrr (by decide +kernel) c460tlrl_closed c460tlrr_closed
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 254859064378369) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trll.values = true := by
  decide +kernel
theorem c460trlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trlr.values = true := by
  decide +kernel
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179872782) c460trll c460trlr (by decide +kernel) c460trll_closed c460trlr_closed
theorem c460trrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrl.values = true := by
  decide +kernel
theorem c460trrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrr.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5557687738219) c460trrl c460trrr (by decide +kernel) c460trrl_closed c460trrr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5635412597386) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1571083345) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 717817477
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00f300038f00200308030e033040301003040330000c030300c0f000cd
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 717817497
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6fc6726c329bf19c9b0ba6e01f26c329b807c9b082b201f26c2e9b800048cca6e0001233293800018000000000602e938000180228e00006020ac800048c
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca6fc9f13320acf27c4ccca6fc6713320acf19c4ccba6fc9f133329b807c4cc82b201f13320acf27c9b0ba6fc9f26c329bf27c9b0ba6e01f1332e9bf19c4cc
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245447502256) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6fc67189729bf19c625ba6e01f189729b807c62582b201f18953748003e1d5652000f87400000032010021c651fa000872747e800003a3e0440450003e1d
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15948f8ce5d4dd2ce33974000328f84100013a3e1053748f8ce5d000801f34a4008719cd29ba6fc9f189729bf27c62582b3c9f1894008727cd29
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245447501349) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537348072) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4153e339941050f93e6556533e4f9741050f8ce650414ce33995374b393e5d5652ce4f9753748f93e5d4dd33e33975594cf8ce5d56523e4f975374cf93e5d
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10d0f93a720434ce4e9c810d0f8ca720434ce329c810d4f8ca720021c6514f8008727453e04153e4f994002000050e002001d14f804d0003a72
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70115737189) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dd2000efcd5948003bf304143e4f34c1053393cd304153e4f34c1050f8ccd30414ce3334c04500003834dd20000e0d59480003830414000f34c1054f8ccd3
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1374cf93bf356533e4efcd5948f93bf34dd2ce4efcd594b393bf34dd33e32fcd594cf8cbf356523e32fcd374b38cbf35652ce32fcd3748f93bf3
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1336959093747) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72292579954) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483025731165) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x393e719c00f9c9d38ca00749f26ce4c7c9cf8c67183e300018000), (unpackWindows 10 3 5 0x20ace537ba6e0040105008a56529ba40020000), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245447502256) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245447501349) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537348072) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70115737189) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1336959093747) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72292579954) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483025731165) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 717817557
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc0c04c3c3cf0cfc3cc0cf000c0c300cc0ff0
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f0800e03343cd030830e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 718617237
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0c00c303030c0301
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380f233040cdc3370f2
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 718617257
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f2003803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 718617277
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3c800ec0c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 718617297
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033003803303c80cdc3370f203073013c04c0c00c0c300c070c1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 718617337
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cd03c800e303030100c0c3000300c1
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 718617457
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f2003b032c3040cdc3340f2
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 718617477
noncomputable def c470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaeb69da6e090a80769b8aaeb675a6e090ad9d69b8aaea000163098a800058c00000000602ab3800018023120000602aba80769b8
noncomputable def c470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc556000ec7400000032015d56000ec761558003b1d242b6759732abada765ccaaea01d973090a80765ccaaeb675973090ada765cc
noncomputable def c470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 621388720568) c470tlll c470tllr
noncomputable def c470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x801eb0c6abada7672d242b69d9cb498ada7672daaeb6759cb490ad9d672daaea01d9cb490a807672d262a01d9cb498ad9d672d
noncomputable def c470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x120eb3ad55755baceb558556eb3ad57155baceb55c5563b3ad540480eceb55000969da1057558eceb5585563b3ad5404c0eceb55
noncomputable def c470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631072833) c470tlrl c470tlrr
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18790497573) c470tll c470tlr
noncomputable def c470trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d56eb4ed561558ed3b55c5563b4ed540480ed3b5501213b3ad5404c4eceb555d573b3ad56155ceceb55c5573b3ad557558ed3b55
noncomputable def c470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8000183800259d68615d560000e0b155800038285573b4ed57155ced3b55c556eb4ed540483ad3b555d573b4ed540484ed3b55
noncomputable def c470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290755648341) c470trll c470trlr
noncomputable def c470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1213b3ab680483aceada5d573b3ab6a155ceceada01203b3ab69755baceada8556000eb697558eceada85563b3ab6a155baceada
noncomputable def c470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x118000120e155ced3ada01213b4eb6804c0003aea8556eb4eb680483ad3ada85563b4eb680480ed3ada5d56eb4eb69755ced3ada
noncomputable def c470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514743514) c470trrl c470trrr
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603499211482) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20462758741) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 11 3 5 0x26098a9215aaea024004662ab8556baac0020000), c470t⟩
theorem c470tlll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlll.values = true := by
  decide +kernel
theorem c470tllr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tllr.values = true := by
  decide +kernel
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 621388720568) c470tlll c470tllr (by decide +kernel) c470tlll_closed c470tllr_closed
theorem c470tlrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrl.values = true := by
  decide +kernel
theorem c470tlrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrr.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631072833) c470tlrl c470tlrr (by decide +kernel) c470tlrl_closed c470tlrr_closed
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18790497573) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trll.values = true := by
  decide +kernel
theorem c470trlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trlr.values = true := by
  decide +kernel
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290755648341) c470trll c470trlr (by decide +kernel) c470trll_closed c470trlr_closed
theorem c470trrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrl.values = true := by
  decide +kernel
theorem c470trrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrr.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514743514) c470trrl c470trrr (by decide +kernel) c470trrl_closed c470trrr_closed
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603499211482) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20462758741) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 718617497
noncomputable def c471tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x23a7a66a2c269ae99a8b023a601ea2c269a807a8b0aa6a01ea2c0989800048c9a6a0001232a938000180000000006026938000180228e0000602a9a800048c
noncomputable def c471tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8e9ea3a4c49a6ba8e93108e9e99a4c49a6ba669312a9ae99a4c423a601e931269a807a4c423a7a8ea2c269aea3a8b0aa6ba8ea2c2a9a807a4c4
noncomputable def c471tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927802034352) c471tlll c471tllr
noncomputable def c471tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2627a66989669ae99a6259a6a01e9896a9a807a62523a7a6698940450003d1d23a601e98971348003d1d0000000c805d348003d1d4d52000f474989807a625
noncomputable def c471tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x47334cb4d0130cd32d340026a36739011c3d32d3404c0f4cb4daa6ba8e9894002007ac2923a7a8e9894989ea3a6259a6ba8e98940026996739
noncomputable def c471tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927802033701) c471tlrl c471tlrr
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927802688708) c471tll c471tlr
noncomputable def c471trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74d31d33557134c74cd5574d2cd33557134b34cd554d52cd33555d348f4cd55c4d23d335540473351b4d01311d32d340470f51b4d011d1d46d353548f4cd55
noncomputable def c471trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2699676100080001439d34c751d55c4d31d47555354c751d5574d2cd47557134b351d5574d23d475571348f51d554d523d47555354b351d55
noncomputable def c471trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328427617621) c471trll c471trlr
noncomputable def c471trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d348003aeb4d52000ebaf13480003834d520000e0c0450000383011ccd4676804747519da011ccd32768047474c9da011c3d4676804c00039ea
noncomputable def c471trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d34c751aeb4d531d46bad3548f51aeb74d2cd46bad354b351aeb74d31d32bad354c74caeb4d523d32badd34b34caeb4d52cd32badd348f51aeb
noncomputable def c471trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2006973729515) c471trrl c471trrr
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19074959834) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19133680461) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 12 3 5 0x13154d669a931323a6023804526a9c4d2e9a40020000), c471t⟩
theorem c471tlll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlll.values = true := by
  decide +kernel
theorem c471tllr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tllr.values = true := by
  decide +kernel
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927802034352) c471tlll c471tllr (by decide +kernel) c471tlll_closed c471tllr_closed
theorem c471tlrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrl.values = true := by
  decide +kernel
theorem c471tlrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrr.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927802033701) c471tlrl c471tlrr (by decide +kernel) c471tlrl_closed c471tlrr_closed
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927802688708) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trll.values = true := by
  decide +kernel
theorem c471trlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trlr.values = true := by
  decide +kernel
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328427617621) c471trll c471trlr (by decide +kernel) c471trll_closed c471trlr_closed
theorem c471trrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrl.values = true := by
  decide +kernel
theorem c471trrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrr.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2006973729515) c471trrl c471trrr (by decide +kernel) c471trrl_closed c471trrr_closed
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19074959834) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19133680461) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 718777217
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f2c3c800ec334032c034c0d0337032
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 718937217
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333038033c3cb0cd03c800ec304f01030430100c0c30cc040cd
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1999097217
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c303030c3301
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e00cf0f203370cd03c800e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
