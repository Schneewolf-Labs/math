import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c382M : Machine 4 := unpackMachine4 21738565397
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcc2ff0bc0203c43f1fc08cccfc300ccf03003003c0c0c3c33ccc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fc3f300ffc3f0cccffefff8cfe3cfbf3ef3f80f3
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 21802565397
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f803f03c40303033c02
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 23082565397
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf803f030bcc230f80f1f008c0c00c03303c33f02
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 24554565397
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f00f8c3e000c0023008c0c00c000c03c7c02
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 24746565397
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03ff308c3e3cf80f1f008c0c00c03303c33f02
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 24810565397
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c433103c430c00c000c3030f0c
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf8003030fcc23c0bf023308c3e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 24874565397
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03ff308c3e3cfbc020c08f0c00c0c0c03c7f02
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 25066565397
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f80f303c40303033c02
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 25386565397
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8ffe30fbc3e33f80f10fc4c0c00c03f0f033c02
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 25450565397
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe3ff8c3ef0f8cfe03c43f100c0c0cf033c02
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 25514565397
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03f30f83c2ff08f3efc080f1f008c0c00c03303c33cc2
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1322637437
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f10fc4ff1c3c0c3c00c3c3003c3c3c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff3f830f3c3fc3ef337c0230f8cfe
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 2602637437
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc0230f80f100c3c3030f0ccd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 3882637437
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff08c3e3cfbcc2f00bf0203083c2
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 7722637437
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cfbcc23f37c02fc0bfc2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 10282637437
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cfbcc2000bc02fc0bfc2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 15402637437
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fbccdf00bc3ef3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 20522637437
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343f13337cfcfcf00fc33f00f1
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c399tll c399tlr
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef30bfcdf00bf02ff0bf3e
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 21802637437
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e3cfbcc23f37c02fc0bfc2
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23082637437
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fff08c3e3cf80c23f37c02fc0bcc2
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1322717437
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f7c0230f80fc00c3c3030f00f1
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 3882717437
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff008c3e03f80f100c3c3030f0cfd
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 7722717437
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cfbcc23ff7c02fc0bfc2
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 10282717437
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cfbcc2f008302fc0bfc2
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 14122717437
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0083ff03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 15402717437
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc0230f80f100c3c3030f0cfd
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 16682717437
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f8c3ef0fbcfef3f40f133f4c3c00c3c30f0f3c02
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 20522717437
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff3c3c33f03f000c3c3030f3cfc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c0230fbcfe
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 21802717437
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280115cd2e5e00457340000003281000115b4a040005ead281000a001a690b9780069a4000000006000598000898cbe60002261f9780069a4
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c80117aecbf20045eb80548000302cbd20000c08002800048e000b7adeb94b97deb7ae5000b15deb94b97c577ae57e5f15deb95f97deb7ae5
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170971821517) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f97822bcde2e5ebbd737805cdeb77d6cbf37addf58b97822bcde7e5e000131805cc5777d6000abbd72d8002d6f5cb62e5e000131b2fcc5777d6
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cd6f5bbfcbf35bd6eff2fc822bbbf0172bbd6eff2fcaef5bbf0000bbd5a5c00056f56972e5f5bd7379f97d6f5cde000008ada5c05c822bbbf
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171020991710) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 673365174) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17ade2bbd6f55dea00441158000), (unpackWindows 6 3 5 0x32fc80b97e5e5cbc0028000), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170971821517) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171020991710) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 673365174) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 23082717437
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff08c3e3cfbcc23ff7c02fc083c2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 8298565497
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f03c7c0200c003c30f0c3e
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 10858565497
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0300f8c3ef00c0023008c3c00c003c03c7c02
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 21098565497
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23658565497
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 746613497
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f008ccdf334c3efcf033c3cf0c3c00c3c30f0f00f1
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 746621497
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d0cc3400f1000c40c3103034303c030f3fff0fcfc0fff0000f03c3c
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c023f00830020ff34ffcd3c008fccd0cf34f0cd0fc3430cd0f334f3cd
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f333fccc33330f0ccfc333cccc3c3e0c0ccff023cc083f020c0f8f033
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 746629497
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f3c03c4ccdf0f033c00c3c3030f0f3c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33e330bcc230f8f3e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 746701497
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f7c3c00c3c3030f00f1
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff7c0230f8cfe
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 746709497
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc0233f7cfdf0f0030f0c0c3c03c4c3e
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 12586565497
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c7c3c00c00f030f0cfc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03330fbc3e33fbc33
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 25386565497
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f10fc7c02f0f0cfc00c03f030f3cfc
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 8938565497
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0bc02fc0bcc20cf0f3c00c033030f00f1
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff3333c3cf33cfcf33cfbc33fcccff3
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 11498565497
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2fc08cc2f3080f1f00833c00c0c3c3cf0302
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cff3ffccccffccccf30cf8f3ef0cfcf3
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 21738565497
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc0f100c0c3c0ff3c02
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 24298565497
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ffbcfe0ffbffef0fbc0230fbc3c00c0c3c03c4cfe
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 42565537
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c03f030f00fc
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33fbcfe3ff8c3e03c43f1f00bc3e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 170637557
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f008c3e03c403030f00cd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 234637557
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0fcc2fc080c230f80f10334c3c00c03303cf3c02
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 426637557
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0c0ff02f308c3e03c40cd00c0c3c3cf3c02
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 490637557
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f8f3efc0bc023c0bcc2033403103c4c3c00c003c3cf0c02
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 554637557
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8303fc0bcc230f80cd0008f3c00c0c3c03c7c02
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 618637557
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303f308c3e3cf80cdf008f3c00c0c3c03c7f02
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 746637557
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3cdf008c3e30f00f100c0cf03fc00cd
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 874637557
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccfcc2fc08cc230f80f1033433c00c0c3c3cf3c02
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1130637557
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0ccff02f308c3e03c40cd00c0c3c3cf3c02
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1194637557
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccfcc2fc080c230f80f10334c3c00c03303cf3c02
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1258637557
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cfbfc230f8333fc080cdf008f3c00c0c3c03c7cc2
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 170717557
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f008c3e03c403030f00fd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 234717557
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e03f80fd00c0c3c03c7c02
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 426717557
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0ffc2fc0bcc230f80f103f4c3c00c03303cf3c02
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 490717557
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3e3cf8fc2330bcc2ff0bc0203c40fd3cf003030f033c0cc7f02
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 554717557
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0ffc2fc0bcc230f80fdf008f3c00c0c3c03c4302
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 618717557
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33cfbfc230f8003fc080fdf008f3c00c0c3c03c7cc2
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 746717557
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fdf008c3e3ff00f100c0c3c33f00fd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1194717557
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83f3ff0bcc20f08c3ef0080f103f4c3c00c03303cf3f02
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1258717557
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f008c3e03c403030f00fd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 42565577
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80fe03c403030f3c02
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1706565597
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30fbf02f308f3e03c433c3cf003c00c033030f3c02
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1770565597
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c3f30bf023308c3e03c4f3c0cc4c3c00c003c0cf3c02
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1834565597
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30fbf02f308f3ef008f3c03c4c3c00c003c0cf0302
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 2346565597
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f83f1f00bffccff0ffc03c70fcf0f00fcc0f00300fc003c30f03fc
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccfffcc0cff33c3f333cfcf3fff8cfef3f8ffe03ccff3
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 2474565597
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03cffc2f3083c230fbc023cf00f130f00300cc003c0cf3f02
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 2602573597
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff008c3e03c403030f000d
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 2602589597
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0230f800d00c0c3c03c4002
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 2602613597
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff008c3e03c403030f000d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 2602629597
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0230f800d00c0c3c03c4002
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 2602653597
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f7c0230f80f100c0c3030f003d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 2602661597
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0230f80f100c0c3c30c403d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 2602693597
noncomputable def c460tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2a62900012ac44c62900012ac400000000cbdb8000005eeebdb8000a900012ac40000500006aa40000592f77aa400000000001800000092f6d18000000baf6d18000005baf77aa4
noncomputable def c460tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x55eeebde0015315eeebde0015310024bde02a6310024bde08a6310024bde02a629baf77ac44c629baf77ac42a62992f77ac44c62992f77ac4000a9baf77ac4000050024bde0
noncomputable def c460tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 728315165380) c460tlll c460tllr
noncomputable def c460tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c5310497bbc58c5310497bbc500000ddd7b695000a90497bbc5015310497bbc5000000197b28100000ddd7b2818a6315eeebde00000000003281000005eda3281000000497b695
noncomputable def c460tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2a63892f775d54c638000125d50000e92f775d5000b892f775d50000e000065d5000b8000125d501531ddd7bbc54c531ddd7bbc58c531ddd7bbc52a638000125d5
noncomputable def c460tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 729571376069) c460tlrl c460tlrr
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 745680929734112) c460tll c460tlr
noncomputable def c460trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xa9000068ae2a629000128ae0000592f6d48e00005baf6d48e015310000091a4c638baf775d5000a9000003020000ebaf775d5000b8baf775d52a638baf775d5000050000048e
noncomputable def c460trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x8c5310000094a015310497b8de000a90497b8b6000a9ddd7b8b64c5310000094a000a9baf778ae2a629baf778ae000a992f778ae2a62992f778ae4c62992f778ae4c629baf778ae
noncomputable def c460trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1343779302877358) c460trll c460trlr
noncomputable def c460trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x15315eeeb4ee2a6315eeeb4ee2a6310024b4ee8a6310024b4ee000055eeeb4ee8c531ddd7b8de00005000cb4ee8c5310497b8de01531ddd7b8de4c531ddd7b8de015310024b4ee
noncomputable def c460trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8a6315eef5c27000055eef5c27015315eef5c272a6315eef5c270153100255c272a63100255c2700000000d5717000005eef57170000500255c278a63100255c27
noncomputable def c460trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2434530789995758) c460trrl c460trrr
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1342714227964126) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1343846193001941) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xddd7b0497bbaf7792f7700012baf6d92f6d5eeeb0024b000cb0000600000), (unpackWindows 10 4 5 0x8a6312a6318c5314c531015314c6292a629000a90000500000), c460t⟩
theorem c460tlll_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tlll.values = true := by
  decide +kernel
theorem c460tllr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tllr.values = true := by
  decide +kernel
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 728315165380) c460tlll c460tllr (by decide +kernel) c460tlll_closed c460tllr_closed
theorem c460tlrl_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tlrl.values = true := by
  decide +kernel
theorem c460tlrr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tlrr.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 729571376069) c460tlrl c460tlrr (by decide +kernel) c460tlrl_closed c460tlrr_closed
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 745680929734112) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trll_closed : every (GhostNGram.checkLocal c460M c460S 3) c460trll.values = true := by
  decide +kernel
theorem c460trlr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460trlr.values = true := by
  decide +kernel
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 3) c460trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1343779302877358) c460trll c460trlr (by decide +kernel) c460trll_closed c460trlr_closed
theorem c460trrl_closed : every (GhostNGram.checkLocal c460M c460S 3) c460trrl.values = true := by
  decide +kernel
theorem c460trrr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460trrr.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2434530789995758) c460trrl c460trrr (by decide +kernel) c460trrl_closed c460trrr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 3) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1342714227964126) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 3) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1343846193001941) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 2602701597
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff008c3e03c403030f003d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 2602709597
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80cff30bf020308c3e0cf40f100f4c3c00c03303cf3c02
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 4138565597
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f8c3e030c0023008c3c00c003c03c7c02
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 4266565597
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023cf00f13008c3c00c033000f033c
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e030c03efc08cc2f308c3e
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 4330565597
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020cc40f1300833c00c003c30f0f3c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e030c03efc08cc2f308c3e
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 4394565597
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c4c02f00833c00c003c30f0f3c
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e030c03efc08cc2f308c3e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 4458565597
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020cf0f3c00c003c30f00f1
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030c33ef30803e30f8f3e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 4906565597
noncomputable def c468tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9a800e8ac62ea003a2b24b9000e8ac2a64003a2b18b9000e8acaae4003a2b0002ba378a4000b78de2900005e37180000000006000003a37180000a001a290006000e8ac
noncomputable def c468tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa995e378ac62e578de2b2ababa378ac62eae8de2b24baba378ac001978de2b24b93a378acaae4e8de2b0a993a378acaaea003a2b00063a378ac62e4e8de2b0a9aba378ac
noncomputable def c468tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523964434604) c468tlll c468tllr
noncomputable def c468tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc5800071a4c960001ce8002ba3748e01520000c08002800048e000b78dd23aabade378ac0000000ca058bade378acaae578de2b0a9ade378ac92eb78de2b000046e3281
noncomputable def c468tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x63a375c62a64e8dd71a4ba800e5c62a6a00397198ba800e5c6aaea00397198b9000e5c692e4003971800600065c64d560001ce9755800073a2a64003971aab9000e5c6
noncomputable def c468tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590614296378) c468tlrl c468tlrr
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523660515500) c468tll c468tlr
noncomputable def c468trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9ade375c662eb78dd71a4b95e375c62a6578dd7198b95e375c6aae578dd71a4baba375c6aaeae8dd718a9aba375c692e4e8dd71aab93a375c662eae8dd7180065e375c6
noncomputable def c468trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1355c6f1ade5d571bc6b79325c6f1ade01531bc6b780c5c6f1ade5c971bc6b7972581d1ade4d560746b780c581d1adeaaeb78dd71805481d1ade4c960746b7975581d1ade
noncomputable def c468trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2524063167942) c468trll c468trlr
noncomputable def c468trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1325c6f1bcb5c971bc6f2c054c6f1bcb4d560746f2d75581d1bcb03171bc6f2c0c581d1bcb4c960746f2c00046f1bb300011bc585c00001d1bb301520746f2d72581d1bcb
noncomputable def c468trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1355c6f19575d571bc655d325c6f195701531bc655c0c5c6f19575c971bc655d72581d19574d56074655c0c581d19575d571bc6f2c05481d19574c96074655d75581d1957
noncomputable def c468trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328695679947) c468trrl c468trrr
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 857623) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698989045190) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178ddd1bc6f103a200380030000), (unpackWindows 17 3 5 0x557592eac5d4a9ad57292e4c5c8a99000c5d569aad725a64b031602a40028000), c468t⟩
theorem c468tlll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlll.values = true := by
  decide +kernel
theorem c468tllr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tllr.values = true := by
  decide +kernel
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523964434604) c468tlll c468tllr (by decide +kernel) c468tlll_closed c468tllr_closed
theorem c468tlrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrl.values = true := by
  decide +kernel
theorem c468tlrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrr.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590614296378) c468tlrl c468tlrr (by decide +kernel) c468tlrl_closed c468tlrr_closed
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523660515500) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trll.values = true := by
  decide +kernel
theorem c468trlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trlr.values = true := by
  decide +kernel
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2524063167942) c468trll c468trlr (by decide +kernel) c468trll_closed c468trlr_closed
theorem c468trrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrl.values = true := by
  decide +kernel
theorem c468trrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrr.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328695679947) c468trrl c468trrr (by decide +kernel) c468trrl_closed c468trrr_closed
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 857623) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698989045190) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 5034565597
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc080f1300bc0230f033c00c033000f0f3c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e3cf80f3ff0803ef3083c23f08c3e
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 5354565597
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8003003c00200c0c3c03c7c02
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 5546565597
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003fc0200c0c3c03c4c3e
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 5610565597
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c0833103c4c020cf0f3c00c003c30f0031
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3003c30f3cf8003330bcc230f8303
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 5674565597
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8003003c00200c0c3c03c7c02
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 5930565597
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8033003c0f100c0c3c30c7c02
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 6186565597
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f130f3c3c00c00f0c3c00f1
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff3f803330fbc3e33f800f
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 6250565597
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003fc0200c0c3c03c4c3e
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 6314565597
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bf02030bcc23cf00f100c033030f3c02
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0fcc00f0c3c33330f8f3e00cc0f3
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 7722565597
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e033ff02f308c3e3cf00f100c033030f3c02
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 9066565597
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c3f30bf023308c3e03c4f3c0cc4c3c00c003c0cf3c02
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 9194565597
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020cc40f1300833c00c003c30f0f3c
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e030c03efc08cc2f308c3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 9258565597
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00833103c4c020cf0f3c00c003c30f0031
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030c00f0c3cc3efc08cc2f308f3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 9386565597
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c3f30bf023308c3e03c4f3c0cc4c3c00c03300cf3c02
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 9450565597
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf30f8cc2f308f3ef00833103c433c00c0c3c3cf3f02
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 9514565597
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c3f30bf023308c3ef00833103c433c00c0c3c3cf0302
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 9578565597
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c303030cf3ef308c3e000ff0203c7c023cf003030f033c0cc4cc2
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 9706565597
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f8cc2f308f3ef00833103c433c00c0c3c3cf3f02
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 9834565597
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f8cc2f308f3ef00833103c433c00c0c3c3cf3f02
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 10154565597
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f020cc40f1f00833c00c033030f0f3c
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cffc2f3083c23f08c3e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 10218565597
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc080f1f008f3c00c0c3c0cf0331
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fccc3ef308fc2ff08f3e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 10282565597
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e033ff02f308c3e03c7c0200c0c3c3cf0302
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 11690565597
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403030f3c02
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 11754565597
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303033cc3e030bcc23cf80f1f008c3c00c03303cf3f02
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 11946565597
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303033fcc230f8f3e03c7c0200c0c3c3cf3f02
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 12010565597
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c433103c433c00c003c30f0f3c
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf8303030fcc23c0bf023308c3e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 12074565597
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0cff308c3e3cf8002f008f3c00c0c3c03c7f02
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 12330565597
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbc0203c4cf1fc0bf3c30c7c3c00c0c3c3cf0f31
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c0333cfbf3e0ccfc0f
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 12586565597
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbf020fc7c02f308f3cfcf0c3c00c00f0f0f00f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c033fcf8cfe0ccfc0f
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 12650565597
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033fcc230f8f3e03c7c0200c0c3c3cf3f02
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 12714565597
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333033cc3e030bcc23cf80f1f008c3c00c03303cf3f02
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 14122565597
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403030f3c02
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 15402573597
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fbc0df00bc3ef3c40f133c4c3c00c3030f0f0c0d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 15402637597
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff008c3e00fc0f100c0c3c30c4c0d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 15402653597
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fbcfdf0080fff0f40f130f4c3c00c3c30f0f0cfd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 15402661597
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 15402669597
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff008c3e03c403030f0c3d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 15402701597
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c43f100c0c3cf0f0c3d
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80fff0f8cfefff7c0230fbcfe
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 15402709597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03f8c3d00c0c3c03c7c02
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 15402717597
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff008c3e03c403030f0c3d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 16682565597
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403030f3c02
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 18346565597
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330ffc0200c0c3c03c4c3e
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 18474565597
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330ffc0200c0c3c03c4c3e
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 18730565597
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 18986565597
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f1f008cfc00c0c3cf0f3cfc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 19114565597
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffcfef0cfc3ff0fbc0230fbc3c00c0c3c03c4cfe
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 20522565597
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaeae8ce2b0a9a800e8acaaea003a2b0a9aba338ac000a001a290002ba338a4000000006000001a2d180000138b4600002ce338a4
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5480d1ab6000a68b5238002ce2d48e4d560001c680548000302aaeb38ce2b000000032810001168ca04002800048e
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728750045356) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x175581d1ace2a6b38cd71aabace335c64d560746b38a9aba335c65d560001ce8a9a80065c6aaea003971aababa335c6
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755c6719d75d56074675c054c6719d74d5719c675c05481d19d75d5719c6b3800000d1697000119c5a5d35581d19d7
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328695155406) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22756661942) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2719ba338ce20744068800e9c5a68b40030000), (unpackWindows 7 3 5 0x155d4a9aaeab4d5602a40028000), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728750045356) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328695155406) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22756661942) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 21802589597
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3fc7ff10f370f10fc7c3c00c0c3c03c73f1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff03fb0fef008c3ef0f8cfe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 21802597597
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc7ff10f340f100c0c3cf0f03f1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fccfef008c3ef0fbcfe
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 21802613597
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00bf002033c403f100f343f3c3fcf0303c000c00f303c0f000f1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc3cfe003fc30ff0fcf8ff3efcf08303e3c0f830fe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21802629597
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf002fc00800f100fc403cd3c0f03c3c000c00c300c0f0fc3c
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3fc3c3e3f0f830feffc08303eff0080f023fc08f03e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 21802653597
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03c43f10ff7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff8cfe30fbc3ef3f80ff
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 21802661597
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0c3cf0f00f1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33f80ff33fcc3e3ff7ffdf00bc3e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 21802669597
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfe30fbc3ef3fbffd0ff4ffd03c403030f3c3c0fc7c02
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 21802677597
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0fbc0230f8cfe3ff43f10ff7c3c00c0c3c03c7ffd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 21802693597
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x65a328100006abca0571dd737aac01775cdeab131dd737aac0000000ca0405d8012aac4c76004aab00028006aa400000000600000572d180000b5cdea9171d8012aac
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb5cb5238bb5800091a8ed77ae6f140548000302000a000123a3b5cab9bc501537ae6f14054cab9bc500012ae5a540005eb96952ed72ae6f14bb5deb9bc5
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99283585) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23b5cab98de2ed77ae637971dd7375d601775cdd75931dd7375d62ed72ae637805d80065d64c760049758002e6f5dbe01537ae62d800280d5dbe8ed6000252971d80125d6
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a639bd73bf6b8e6f5cef2a6209573bf6b88255cef000b9bd73bc00000d579700019bd5e5ca98e6f5de62a62095779b6b88255de6dae39bd77980028255cef
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454002047198) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22761150646) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5ccab9ae6f9bd412a80d500255cb40030000), (unpackWindows 10 3 5 0x171da63b0177b5c4a98c76b2ed602a40028000), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99283585) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454002047198) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22761150646) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 21802701597
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020ff4ffdfff40f100c0c3cf0f03f1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffef0f8cfef3fbffe
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 21802709597
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0bcc2fff43fd3ff7c0203c4f3cfcf0c3c00c0330f0f03f1
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe03fff3e33fbc3eff08c3e3cfbcfe
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 23082565597
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03fffc2f3083c230f80f1f008c3c00c03303cf3f02
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 24746565597
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3ef30bfc23cf80f1f008c3c00c03303cf3f02
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 24810565597
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc080f1f008f3c00c0c3c0cf0331
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0cc3ef308fc2ff08f3e
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 24874565597
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3ef30bfc23cfbc020c08f3c00c0c3c03c7f02
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 25386565597
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc0230fbc3ef0f00f100c03f030f03f1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbffe0fcccff
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 25450565597
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef008c3ef0f80f100c0c3cf0f03f1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbffe0fcccff
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 25514565597
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff30f83c2ff08f3efc080f1f008c3c00c03303cf3cc2
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 11946757217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e000f00330340cd00c0c3003c7c02
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 24746757217
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023034f0d0334f3000c0c300cc00f1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030f0c300ff003f308c3e3cfb303
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 8298757217
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300fc0200c00f13034c3e
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
