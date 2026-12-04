import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2470M : Machine 4 := unpackMachine4 18985445337
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc30ff0c3cc33fc0c0cc33f30c0f033f00c03030300c000c0000c3c030fc0c
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7f0323ccc4f0313f0c4ff313ff30f3ccfcf30fccc3c333f0ccff333ffcc
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cffcf3fcccff033ff0cfff330c0fbf3f2fffcbf0f2fcccbff32ff3c83c3e
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffcf3ff3f3fffcfffcfffff3f3c3fffc3ffffcff03ffccfff0ff
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 18985445377
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cf1f3c7c3100c0cccf3300f1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fff3ef0f833e3cfbc33
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 18985445597
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 20521445237
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30f8cffc3c7c3103c7c323f303cccf300cc00c000cc333fcc
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 20521469257
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc3203370cd00f80f130c7c313f300300f333ccff330f1
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 20521509257
noncomputable def c2475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x164001ecd62f90007b350000000ca0405480002818be20000a040002da32812d5f65b6510b5780ed9447c5f65b651000280ed92400000000600000596d1807c5e03b6510002d96d954
noncomputable def c2475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a7b2df662f8aecb7d98be27b2df662f880077d9abe2001df66af89ecb7d98be4bb2ecd4054aecbb350164bb2ecd62f91ecbb3501527b2ecd40591ecbb35abe47b2ecd6af92ecbb35
noncomputable def c2475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953058482997) c2475tll c2475tlr
noncomputable def c2475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c5e03d9728b5780f65ca2d5f65da2b8b5780f68ae7c5f65da2b800280f65ca000b65daa98002d96d48e7c5e0002279f128000382016abb2df64a928000382000a0001239f1780f68ae
noncomputable def c2475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2af8aecb6bf016abb2dafc05a9ecb6bf8be27b2dafeaf89ecb6bf8be2bb2dafeaf8800769700007b2da5c05480076977c5f65d9728b57d9765ca8be2001da5c0002ecb697
noncomputable def c2475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764896714) c2475trl c2475trr
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2952973301721) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x165d807b596d5d967b2c0038000), (unpackWindows 8 3 5 0x16b57c62f896af7c5e02a40028000), c2475t⟩
theorem c2475tll_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tll.values = true := by
  decide +kernel
theorem c2475tlr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tlr.values = true := by
  decide +kernel
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953058482997) c2475tll c2475tlr (by decide +kernel) c2475tll_closed c2475tlr_closed
theorem c2475trl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475trl.values = true := by
  decide +kernel
theorem c2475trr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475trr.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764896714) c2475trl c2475trr (by decide +kernel) c2475trl_closed c2475trr_closed
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2952973301721) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 20521589257
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f40ff1303f4f031000c00ff00cf3000f1
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ffe3c3fc303e3fff7f0320cfc833fe
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 20521453277
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff33c3103c73cc00c30300f30fcc
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03fb0fe33fcc3ef3c4c0df0cbc3e
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 20521509277
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4fcc00c03cccf33fcc
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0fe33fcc3ef0c803ec0f80fe
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 20521589277
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3f8cff30f8c3df0c80fe03c7fccf0c73cc00c03cc3f330f1
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 20521469297
noncomputable def c2480tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ccf0f3033ccc0f33f3f000f30c3ccccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c2480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cdfffc430cdcffc7cff10ffc4fff1c3fc700f103fc4f031fcf333031003c4cff1
noncomputable def c2480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2480tll c2480tlr
noncomputable def c2480trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fef00f8303efc0cbffcd3c0c8c03ecff37cfcd0ff370fcdfc3340fcd33f34ffcd
noncomputable def c2480trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff0c3fcc0fff03ff30ff003fcf3fefcff833fe30ffbc3feccffb00ff
noncomputable def c2480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c2480trl c2480trr
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2480t⟩
theorem c2480tll_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tll.values = true := by
  decide +kernel
theorem c2480tlr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tlr.values = true := by
  decide +kernel
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2480tll c2480tlr (by decide +kernel) c2480tll_closed c2480tlr_closed
theorem c2480trl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480trl.values = true := by
  decide +kernel
theorem c2480trr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480trr.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c2480trl c2480trr (by decide +kernel) c2480trl_closed c2480trr_closed
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 20521477297
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033cc
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 20521533297
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff0320c0f8c0ff3c0c400f1000c033f00cf300ffd
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 20521557297
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc03f30fff03c33033cc3cfc00ff0000c0f0f00cfc03ff0
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff4f3fd03ff43ffd03fc4f0fd3ff30f031003c433fd
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff3c3fff0fff00fff03f0c0f833fe0fff8c0ff
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffffcfff0fffcfffffcffc0ffff0ffc33ff3cffccfff
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 20521445337
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313fcc433cc000c00c3003c303fcc
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f0f8f0ff3f3fffff2ff0cbff32fcfc8303e
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 20521453377
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc4f3f1003c4f0f1fc3c7f3cc3c0c433cc000c3c0303cf33f031
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffffcf8f0fefc3f80f3e0fcf8303efc037f032fc0f8ff3e
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 20521461377
noncomputable def c2486tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f00cfc333f03cfc0c3f0000c003f0c0fc3c3f0
noncomputable def c2486tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7c0313c0c40031ccf30f3ccfcf330031
noncomputable def c2486tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2486tlll c2486tllr
noncomputable def c2486tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c2486tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400cdc0337c00d3ffc7fff100037f00d
noncomputable def c2486tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2486tlrl c2486tlrr
noncomputable def c2486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2486tll c2486tlr
noncomputable def c2486trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcdc3f34cfcdf3f37c3cd00f3703cd30f340fcd
noncomputable def c2486trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf8303e03cfb30323ff37ffcd0c0cbf032
noncomputable def c2486trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c2486trll c2486trlr
noncomputable def c2486trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8f0fefc3f8ff3ef3cf83f3ecfcfbff3e
noncomputable def c2486trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ffc0ff3c3ff00ff3cffbf3fe003fcc0ff
noncomputable def c2486trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c2486trrl c2486trrr
noncomputable def c2486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c2486trl c2486trr
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2486t⟩
theorem c2486tlll_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlll.values = true := by
  decide +kernel
theorem c2486tllr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tllr.values = true := by
  decide +kernel
theorem c2486tll_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2486tlll c2486tllr (by decide +kernel) c2486tlll_closed c2486tllr_closed
theorem c2486tlrl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlrl.values = true := by
  decide +kernel
theorem c2486tlrr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlrr.values = true := by
  decide +kernel
theorem c2486tlr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2486tlrl c2486tlrr (by decide +kernel) c2486tlrl_closed c2486tlrr_closed
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2486tll c2486tlr (by decide +kernel) c2486tll_closed c2486tlr_closed
theorem c2486trll_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trll.values = true := by
  decide +kernel
theorem c2486trlr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trlr.values = true := by
  decide +kernel
theorem c2486trl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c2486trll c2486trlr (by decide +kernel) c2486trll_closed c2486trlr_closed
theorem c2486trrl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trrl.values = true := by
  decide +kernel
theorem c2486trrr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trrr.values = true := by
  decide +kernel
theorem c2486trr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c2486trrl c2486trrr (by decide +kernel) c2486trrl_closed c2486trrr_closed
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c2486trl c2486trr (by decide +kernel) c2486trl_closed c2486trr_closed
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 20521493377
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f8f0fffc0c8303e03cf800f10cfc433cc000c0f00c3c0c7f00d
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 20521501377
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc4000d0cfc4ff31003c40ff13f0c400313c0c433cc000c003f00ff30f331
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd3fc37f30d0fc37ff0d0cc34fc0dff0340c0d3c037f00d0f034f30d
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cbf3f2ffccbfc32fcccbf0f2fc0cbffcd0c0cbf3cdff334f3cd3ff343c32
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c3fcfffe003fcfcff3cff8fcfe0cff80f3e0c0f83c3e3c3f83ffe
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 20521509377
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1fc03400f10cfc4f3f1fcf30f031000c033cc3cf33f031
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffff3e3c3fbf0fe03cf83f3e0c0f8f03efc0f8ff3e
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 20521517377
noncomputable def c2490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c4f3ccfcf33f0cc000c030cc3c33033cc
noncomputable def c2490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc034f3f1fcfc7f0f1003c430f13c3c433f1
noncomputable def c2490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2490tll c2490tlr
noncomputable def c2490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8f33efccf8033e0c0f8f03efc0f8333e
noncomputable def c2490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fff03f3c3fff0fe3fcfbff3e3c3f8f03f
noncomputable def c2490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2490trl c2490trr
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2490t⟩
theorem c2490tll_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tll.values = true := by
  decide +kernel
theorem c2490tlr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tlr.values = true := by
  decide +kernel
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2490tll c2490tlr (by decide +kernel) c2490tll_closed c2490tlr_closed
theorem c2490trl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490trl.values = true := by
  decide +kernel
theorem c2490trr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490trr.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2490trl c2490trr (by decide +kernel) c2490trl_closed c2490trr_closed
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 20521533377
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f1fc0f433f1fc0c400f13cfc4f3ccfcf33f00c000c3f0300cf30f031
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcf0fe3fcfbff3efc3fbf03e03cf8303efc3f7f0323c0f83f3e
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 20521541377
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc400f10cfc4f3f1fcf30f031000c033cc3cf33f031
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcf0fefc3f8f0ff0fcf8ff3efc0c8303e03cfbff3e
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 20521549377
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f433f13cfc7f3f1fcf30f031000c033cc3cf3000f1
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff3c3fbf0fe3c3fcff3e0c0f80f3e0fcfbff3e
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 20521573377
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f1fc3c400f13c3c433f13c0c4f3ccfcf33f0cc000c0f0cc0cf33f031
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3c3f8ff3effcfbf0fe03cf8f33efccfbf03efc0c8303e0ccf83f3e
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 20521581377
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff433f103fc4f031000c033cc003c43ff1
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff8f0ff0cff8f3fe0fff8303e03cfbfffd0fff4fffdfc0c8f0fe
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 20521589377
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe3c3fff0320c0f80f3e003c433f1000c033cc3c0c7f03d
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 20521597377
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe3c3fff0320c0f80f3e003c433f1000c033cc3c0c7f03d
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 20521461397
noncomputable def c2498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ea80000a074de80ef8d001560000a051aa0000281c23403be340abd00ef8d0000000006000003ecf180000a03becb26bd00ef8d0
noncomputable def c2498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x559df6d3d6e10001f4f51358007d3d5cd6001f4f66bd0000a1d0000000ca0400059e3281c23400028774de8000a1d
noncomputable def c2498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913944801921) c2498tll c2498tlr
noncomputable def c2498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001638ab28000382d50a0000e0bb42800038244d677c67a57359df19e92af403bdb65b841df19e9015677c67a57a69df1c75
noncomputable def c2498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1df679746a8001de5d7aa00077976f68001de5e6b980ef5c65e9a001fafb08980ef5c62ae603bd7180558007797
noncomputable def c2498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736949646) c2498trl c2498trr
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632469570629) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df67d9e03bc0038000), (unpackWindows 18 3 5 0x34decd7a2af5846b4dc37b45ea88d526b99573c226bd35735a26b0156dc200028000), c2498t⟩
theorem c2498tll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tll.values = true := by
  decide +kernel
theorem c2498tlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlr.values = true := by
  decide +kernel
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913944801921) c2498tll c2498tlr (by decide +kernel) c2498tll_closed c2498tlr_closed
theorem c2498trl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trl.values = true := by
  decide +kernel
theorem c2498trr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trr.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736949646) c2498trl c2498trr (by decide +kernel) c2498trl_closed c2498trr_closed
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632469570629) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 20521493397
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c034fc0d003c4fc313fcc403f10ff303c0c0cf300cf0000c000f00c030f031
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fcffff03cfc3cfe000fcf0ff0f0fbfff20c0fbff32fc0cbfc32fcfc830fe
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 20521501397
noncomputable def c2500tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f13f0c4f3313fcc43fcc000c403f0000c00cf00cf30f031
noncomputable def c2500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0d3c334330d3cc343f0d030343c0d00034300d3c034fc0d
noncomputable def c2500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2500tll c2500tlr
noncomputable def c2500trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcbfff2ffccbf0f2ff3c83c32ff0c830323cf34ffcdfc0cbf332
noncomputable def c2500trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc00ff3c3fcfcff0cff83ffe0f0f830fe0f3f80f3f
noncomputable def c2500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2500trl c2500trr
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2500t⟩
theorem c2500tll_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tll.values = true := by
  decide +kernel
theorem c2500tlr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tlr.values = true := by
  decide +kernel
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2500tll c2500tlr (by decide +kernel) c2500tll_closed c2500tlr_closed
theorem c2500trl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500trl.values = true := by
  decide +kernel
theorem c2500trr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500trr.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2500trl c2500trr (by decide +kernel) c2500trl_closed c2500trr_closed
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 20521509397
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3400f100fc4f00d0ff30f031000c00cf00cf30ff31
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f3f80f3f3c3fc3c3efcfcbfff20c0f830fe
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 20521533397
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc4f031003c433cc0f333fcccfcf3030ccfcfc3f00c033c00030fc0c3f0f0ff3c3f0cc
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff03cfcff3f00cfc3cfe3c0fcf33f0c0f8fffdfc0c8f0fd3ccf4ff3d3cff430fe
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 20521541397
noncomputable def c2503tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36be80ef854eafa03be1536bebe1962ceafb96658b0a9dbe1962ceafaf8658b0002e593b242a7796658b00004ecf180000000006000003ecf180000a03bec936bee59962c
noncomputable def c2503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152c9db6f7abe80ef5c1dafaf8656c7abebe195b1015277db6f7abe8000a9ddafb96656c400059e32815f6a0000a040000003281dafa0002a77abee5995b1
noncomputable def c2503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2503tll c2503tlr
noncomputable def c2503trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5f56ccb3b997d5c32cee65f56001faf93b5b32cece4ed70cb3b38002becf48e000b3b3d23bb5280003822a77964d764a928000382000a00012393b58007ebe
noncomputable def c2503trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ed677c33dd7d59df0cf75f56ccb33dd3b5c32ccf75f570cb33dc054b32c9ef01530cb27bc0001df67970152001de5d7da80077970000c9d9e5d3b5b32ccf7
noncomputable def c2503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637890330342) c2503trl c2503trr
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729474332121) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e19cb32c9d8efb65933be13b3df6780ef8658ccb00038000), (unpackWindows 9 3 5 0x757ddafa54ed7daafab4ed602a40028000), c2503t⟩
theorem c2503tll_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tll.values = true := by
  decide +kernel
theorem c2503tlr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlr.values = true := by
  decide +kernel
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2503tll c2503tlr (by decide +kernel) c2503tll_closed c2503tlr_closed
theorem c2503trl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trl.values = true := by
  decide +kernel
theorem c2503trr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trr.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637890330342) c2503trl c2503trr (by decide +kernel) c2503trl_closed c2503trr_closed
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729474332121) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 20521549397
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3d003c403f13c0f43fcc000c00cf00cf30f031
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0f3f3c3fc30fefcfcbfff20c0f83cfe
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 20521573397
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d3c0c400f100fc43ccc000c00cf00c33033cc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc033f03cfc30fe3fcf7f0320c0f83cfe
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 20521581397
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd3f3f430fd3c0f4ff3d3c3f400f100fc433cc000c00cf03c0c40ff1
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3c3fc33fe0c3f83cfe0fff8fffdfc0c80ffd0cff4f3fd0fff4303e
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 20521589397
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcf0ff0c3fbf0320c0f83cfe3c0f400f100fc433cc000c00cf03c0c4ff3d
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 20521469437
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0f8c3e33ffccd03c70f13337c32
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 20521477437
noncomputable def c2509tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3f3f003fc03ff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c2509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33400f103fc4f0cd3cff3f3fc3c3f3f0fc0cff0f031
noncomputable def c2509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c2509tll c2509tlr
noncomputable def c2509trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffbf0320c0f833fe0ff34ffcd3cf37f3cd03f37ffcd
noncomputable def c2509trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffffc3fc03ff303ffc0ff3c3fcc3ff
noncomputable def c2509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c2509trl c2509trr
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2509t⟩
theorem c2509tll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tll.values = true := by
  decide +kernel
theorem c2509tlr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlr.values = true := by
  decide +kernel
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c2509tll c2509tlr (by decide +kernel) c2509tll_closed c2509tlr_closed
theorem c2509trl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trl.values = true := by
  decide +kernel
theorem c2509trr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trr.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c2509trl c2509trr (by decide +kernel) c2509trl_closed c2509trr_closed
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 20521509437
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ffcfff3c3133f3cfc00c3c30f0f03fc
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3efcf8cff30fbc3e3337ccdf0c833e
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 20521517437
noncomputable def c2511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c2511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c2511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2511tll c2511tlr
noncomputable def c2511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cfe30fbc3e3cfbf32f3cbfcdf334fcdf0cbff2
noncomputable def c2511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f3ffbffe30fcf3f
noncomputable def c2511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2511trl c2511trr
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tll_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tll.values = true := by
  decide +kernel
theorem c2511tlr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tlr.values = true := by
  decide +kernel
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2511tll c2511tlr (by decide +kernel) c2511tll_closed c2511tlr_closed
theorem c2511trl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trl.values = true := by
  decide +kernel
theorem c2511trr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511trr.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2511trl c2511trr (by decide +kernel) c2511trl_closed c2511trr_closed
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 20521557437
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3203c4cfdf3f4c3e
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 20521589437
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fcc3e33f7cfdf0c83fe
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 20521597437
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd33f7cfdf0c8ffe
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 20521469457
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3e33ffc323337ccdc0f80f130c7c313ff00300ff33fcfff30f1
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 20521477457
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 20521509457
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7ffc00c03fc3ff3c31
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3e33fc33ef0c8c3ef0f8f3e
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 20521517457
noncomputable def c2518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4ffcfff3c3133f3cfc00c00f003f03fc
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdf034f0d0fc7ff13037f0d
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2518tll c2518tlr
noncomputable def c2518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbf3e33fbcfe30fbc3efccbcf2ffc8f3e
noncomputable def c2518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f00fcc3ff0fff3f
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tll.values = true := by
  decide +kernel
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tlr.values = true := by
  decide +kernel
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518trl.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518trr.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 20521589457
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3230f8ffe33f7c3103c4ffc00c03fcfff3cfd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 20521597457
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 20521509477
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f8c3ef0fbcfef037c3103c4ffc00c03fcfff3c32
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 20521517477
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c00fc33f03fc
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fccfef0c8c3ef0fbcfe
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 20521589477
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4ffc00c03fcfff3c3d
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 20521597477
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4ffc00c03fcfff3c3d
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 20521445497
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3230f8cfffff3c3100c03fc3ff00f1
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 20521477537
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3433cd3cf340ff13c0c400f13c33433fc0ffc0fff03cfc000303c3c033f003fc00ffc
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 20521509537
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037ccdf3c43f1ffc7ffcf0c43fc00c03f03ff00f1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe3ffbffe3cfbf3ef0c8c3ef0f8cfe
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 20521517537
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc37ccdff37ff103c7cf10fc7c0d
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefcf8cfef3fbc3ef3cbff230f8f3e
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 20521557537
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffc3fff0f0310cff0f3fc000c00ff03c3f00ffc
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffff03f3c3fff0ff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 20521589537
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc00c03f00ff3ffc
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fccfefff7c3230fbcfe
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 20521597537
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc00c03f00ff3ffc
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffccfefff7c3230f8ffe
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 20521469557
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f13cff3f3fccc0c7c3fc0cff303fc000c003fc30ff333fc
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cdfffc430cdcc3343ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2532tll c2532tlr
noncomputable def c2532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8303e3c0cbf032300fb3fcd3ff37cfcdc3f34cfcd0ff37ffcd
noncomputable def c2532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3fe0c3ff30ff0cffb33fec0ff8c3fef0ff8f3fe
noncomputable def c2532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2532trl c2532trr
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532trl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trl.values = true := by
  decide +kernel
theorem c2532trr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trr.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2532trl c2532trr (by decide +kernel) c2532trl_closed c2532trr_closed
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 20521477557
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 20521557557
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff40ffd3c3f400f103fc433fd3fff00ffc0fff033fc000c0f0fc3cff0f031
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fc3ffefc0fc303e3fff7f0320cffbf0ff
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 20521461577
noncomputable def c2535tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c4f0313cff3f3fc000c7c3f00cff303f0000c003f030fc333fc
noncomputable def c2535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0034c0cd3ffc7fff1c0037cff10ffc70ff1c03c40ff133fc73ff1
noncomputable def c2535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2535tll c2535tlr
noncomputable def c2535trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff8f3fefc0c8303e0cff8f3cdfcf3433cd3c337f0cdccf343032
noncomputable def c2535trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffffff800ffc03fc3ffecfff8cffe03ffb0ffef3ff8fffe
noncomputable def c2535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c2535trl c2535trr
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2535t⟩
theorem c2535tll_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tll.values = true := by
  decide +kernel
theorem c2535tlr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tlr.values = true := by
  decide +kernel
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2535tll c2535tlr (by decide +kernel) c2535tll_closed c2535tlr_closed
theorem c2535trl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535trl.values = true := by
  decide +kernel
theorem c2535trr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535trr.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c2535trl c2535trr (by decide +kernel) c2535trl_closed c2535trr_closed
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 20521477577
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff34f3cd03f34f0cd003c40ff10cf3433fc0ffc0fff03cfc000303c3c033f003fc0f031
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30ffcf0ff00fffc3ff303fc3ffef00fc33fefc0c8303e03ffbc0ff
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 20521501577
noncomputable def c2537tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31003c40c313f0c4f3310fff00031000c003f00cff0f031
noncomputable def c2537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3433cd3cf343fcd0fc34f0cd03034330d03c34fccd
noncomputable def c2537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2537tll c2537tlr
noncomputable def c2537trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f2fffcbff32fc3cbfcf20cccbf332fc0c83c32ff0c83f32
noncomputable def c2537trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0cff3f3fcf3ff0fff800ff0f0f833fe03ff8f0ff
noncomputable def c2537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2537trl c2537trr
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2537t⟩
theorem c2537tll_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tll.values = true := by
  decide +kernel
theorem c2537tlr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tlr.values = true := by
  decide +kernel
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2537tll c2537tlr (by decide +kernel) c2537tll_closed c2537tlr_closed
theorem c2537trl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trl.values = true := by
  decide +kernel
theorem c2537trr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trr.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2537trl c2537trr (by decide +kernel) c2537trl_closed c2537trr_closed
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 20521509577
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323cf37f3cdfc034f3f1fcfc433cd003c4f031fc0c4f3fc000c033fcfcff033f1
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fff80ffe0fffbfffe3c3f8ff3effcf80f3e3c0fbf03e0fcfbf0fe
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 20521533577
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fdfc0f4f031003c4f0fd3cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fff80ffe0fffbfffe3cffbf0fe0cff8303efcff7f0323c3fbf3fe
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 20521541577
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f400f1fc0f4f0fdfcff0f031000c033fc3cff3f031
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcfffeffff8f0ff0c0f80ffe3cff7f3fdfc0c83ffe
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 20521549577
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff7f03d0cff4f3fdfcff0f031000c033fc3cff000f1
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff3fffbfffe3c3fc0ffe0c0f8f0fefc3f83ffe
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
