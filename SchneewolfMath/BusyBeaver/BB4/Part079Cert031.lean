import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2310M : Machine 4 := unpackMachine4 17730295327
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c8f3323cf34ffcd3c0c800313c334330c000000c0c0fc30fccd
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fffcf3fcfcffff3fcccfff33003cbf033ff0cff0f3
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 17730295347
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c8f3323cf34ffcd3c0c80c0d3c3343f0c00000330c000c4fccd
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fffcf3fcfcffff3fcccfff33003cbf033ff0cff0f3
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 17730295427
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343f0d3c3340c0d0fcf000310cc340c3c3cf00ffc03c30000000cc003f003f300333c
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fffff30c0fffcf3ffccff0f3fcfcffc33003cbf0333ccc8ffcd3c0c8fc323fccbf333
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 17730295467
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3c80f233cbc33f3340313334f3c000033cfcf3c32
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 17730295487
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc323ff34f03203f34fccd0cf343fcd030c43f3c000c4333c000000f0003cf0f0cd
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc3c3f3ffcff3f30ffcffff30cfccf0f33f3cffc33003cbf033ffcccf3f3
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 17730295547
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0323f0c8f3cd03334fccd3ff340031030c4333c0000003000fcf0f0cd
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3fff3cff3f3fffcff333ffccff0333fcc800f2ff0cff0f3
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 17730303207
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c8f3323cf34ffcd3c0c83f0d3c3340c0d0000000310cc34fccd
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fffcf3fcfcffff3fcccfff33003cbf033ff0cff0f3
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 17730319207
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffc3330fc33f33cbc3203c8ccd0000031f337cf2
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 17730335327
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330ffcfdf0c80f2f030031000000c3030cfd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 17730375227
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cbc3330ff0f2f3f7c3203c8cf2
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 17730375327
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c8f0fd3f3f4fffd0cf303fcc000000c0003c300031
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcfcffff30c0fffc333fcc800f2fc0cfff33
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 17730375427
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0c80f2f0cccfd00c4c3df0f7cfd
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 17730375447
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330ffcfdf0c80f2fff003100003fc3ff0cfd
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 17813447227
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0303c0cf00c0ccc000c000030000c030c0
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320cc4f31fcc4c313c33f0c00c7c31
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2323tll c2323tlr
noncomputable def c2323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fcef03bf0e03cbcf2ffc80ce
noncomputable def c2323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ffccfcf3ffcfc3f
noncomputable def c2323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2323trl c2323trr
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323trl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323trl.values = true := by
  decide +kernel
theorem c2323trr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323trr.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2323trl c2323trr (by decide +kernel) c2323trl_closed c2323trr_closed
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 17813447247
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2c0c40f1c3c4f0cfc33c0c0000c0c0c30031
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0ffc0e3338ff2f3c83f2ffcbcce
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 17813447267
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8031c0c4f0c000030ccc33f0c
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fcccec3c8cf2f3cbcce
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 17813447287
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f0c80f233c8f0cfc33c0c0000c0c0c30031
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc3ccc3ff0ff033f0cccceffcbc0ef3380f3
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 17813447327
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcbc0e03cbc32fccbcf2fc3030c3c30c0c000000cf030031
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3ff3cfc33fcccfce333bcceff3bff3
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 17813447367
noncomputable def c2328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310c30f0cfc30c0c00003000033c0c
noncomputable def c2328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e303bcf2f0cbf3203cbff2
noncomputable def c2328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2328tll c2328tlr
noncomputable def c2328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccfce0338ccef33bfce
noncomputable def c2328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2328trl c2328trr
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tll_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tll.values = true := by
  decide +kernel
theorem c2328tlr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tlr.values = true := by
  decide +kernel
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2328tll c2328tlr (by decide +kernel) c2328tll_closed c2328tlr_closed
theorem c2328trl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328trl.values = true := by
  decide +kernel
theorem c2328trr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328trr.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2328trl c2328trr (by decide +kernel) c2328trl_closed c2328trr_closed
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 17813447387
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3bff2f0380f23ccbf32f3c8c32fc300310c300003033c0c3c33c32
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fc03f30fcf3ff3cfc33fccffcef338fce00cfff3
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 17813447447
noncomputable def c2330tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c000030030f033c
noncomputable def c2330tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203cbff133c7cf13fc7c32
noncomputable def c2330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2330tll c2330tlr
noncomputable def c2330trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff3bccef03bf0e33383ce
noncomputable def c2330trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2330trl c2330trr
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330tll_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tll.values = true := by
  decide +kernel
theorem c2330tlr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tlr.values = true := by
  decide +kernel
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2330tll c2330tlr (by decide +kernel) c2330tll_closed c2330tlr_closed
theorem c2330trl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330trl.values = true := by
  decide +kernel
theorem c2330trr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330trr.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2330trl c2330trr (by decide +kernel) c2330trl_closed c2330trr_closed
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 17813447467
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff33bcf2333bc3303c8031f0c8f3c000033cfcf0cf2
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 17813447487
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333bc0efc3bcf2fcc80f2ffc80313cf3f3cf0f00000c00c3c0cf3c32
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0ffff330fcf3ff3cff3333cffce0f38fcef0ccff3
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 17813447527
noncomputable def c2333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00000c00f03c3c
noncomputable def c2333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8331f0cbffcf3f03fc3ff0031
noncomputable def c2333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2333tll c2333tlr
noncomputable def c2333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff3bf0ef3cbff2f038cce
noncomputable def c2333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2333trl c2333trr
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tll_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tll.values = true := by
  decide +kernel
theorem c2333tlr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tlr.values = true := by
  decide +kernel
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2333tll c2333tlr (by decide +kernel) c2333tll_closed c2333tlr_closed
theorem c2333trl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333trl.values = true := by
  decide +kernel
theorem c2333trr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333trr.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2333trl c2333trr (by decide +kernel) c2333trl_closed c2333trr_closed
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 17813447567
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0effcbc0e03cbc32fccbcf2fcf033c3cf0c3c0000300f0f0031
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3ff3cfc33fcccfce333bcceff3bff3
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 17813447587
noncomputable def c2335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf3f3c00c7c3c000003c30f033c
noncomputable def c2335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bff203cbcf20fc8c0e
noncomputable def c2335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2335tll c2335tlr
noncomputable def c2335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc33f338fceff3bf33
noncomputable def c2335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c2335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2335trl c2335trr
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tll_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tll.values = true := by
  decide +kernel
theorem c2335tlr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tlr.values = true := by
  decide +kernel
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2335tll c2335tlr (by decide +kernel) c2335tll_closed c2335tlr_closed
theorem c2335trl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335trl.values = true := by
  decide +kernel
theorem c2335trr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335trr.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2335trl c2335trr (by decide +kernel) c2335trl_closed c2335trr_closed
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 17829447327
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc0f233fbcfef030031000000c3033c32
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 17829447527
noncomputable def c2337tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ae20db72f26b8d7adcbc9ae2d6b72f26b8edadcbc9ae3d6b72f00006f3da9c3cee000369000067b51000000000040000057b51000001daf6a70079b73daac
noncomputable def c2337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717b5ad6e45c5fb6b5b91717b73d6d45c5fbcf5b50079801bcdc000f9ed7b300038379ecc3cd6d6e7b10f35edb9ec43cd7d6e7b11717f6bd6d4
noncomputable def c2337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660975172796) c2337tll c2337tlr
noncomputable def c2337trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e79ed56280798009bae00015114e08079800058a01e75ed562800000022810001da88a05717e7ad6e45c5e0db5b91717d7ad6e45c5e006db900000045382
noncomputable def c2337trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf35b73d8d73cd7bcf635c0038002997000fda8a65cf35f6bd8d79ae3d6e5fda6b883797f69ae39ed5fda6b8b5b97f69ae3b6e5fd8f358000483
noncomputable def c2337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660958427126) c2337trl c2337trr
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586979591908) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1bcf5b9ef6bd00360de7adcedb96b739ed6bdae7adaf5a0db7ad6edad6b5bda880010000), (unpackWindows 5 3 5 0xf39ae279ac0038000), c2337t⟩
theorem c2337tll_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tll.values = true := by
  decide +kernel
theorem c2337tlr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tlr.values = true := by
  decide +kernel
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660975172796) c2337tll c2337tlr (by decide +kernel) c2337tll_closed c2337tlr_closed
theorem c2337trl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trl.values = true := by
  decide +kernel
theorem c2337trr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trr.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660958427126) c2337trl c2337trr (by decide +kernel) c2337trl_closed c2337trr_closed
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586979591908) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 17845447227
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3fbc3330ffcf203cb0f233c8cfe
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 17845447287
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f200c703130cb3cc3f330cc00000cc0f33fcc
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03f30ffc3f33fbcfe33cbcf230fbc33
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 17845447327
noncomputable def c2340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00003000033c0c
noncomputable def c2340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fccbfccf3303cc3f30031
noncomputable def c2340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2340tll c2340tlr
noncomputable def c2340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfeffcbc3efcfbcfe
noncomputable def c2340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2340trl c2340trr
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2340t⟩
theorem c2340tll_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tll.values = true := by
  decide +kernel
theorem c2340tlr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tlr.values = true := by
  decide +kernel
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2340tll c2340tlr (by decide +kernel) c2340tll_closed c2340tlr_closed
theorem c2340trl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340trl.values = true := by
  decide +kernel
theorem c2340trr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340trr.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2340trl c2340trr (by decide +kernel) c2340trl_closed c2340trr_closed
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 17845447367
noncomputable def c2341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c2341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ef3cbff2f0fbf320cc7c320cc80f2
noncomputable def c2341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2341tll c2341tlr
noncomputable def c2341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fffbc33fccc3fefcf8cfef3f8ffe
noncomputable def c2341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c2341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2341trl c2341trr
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341tll_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tll.values = true := by
  decide +kernel
theorem c2341tlr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tlr.values = true := by
  decide +kernel
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2341tll c2341tlr (by decide +kernel) c2341tll_closed c2341tlr_closed
theorem c2341trl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341trl.values = true := by
  decide +kernel
theorem c2341trr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341trr.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2341trl c2341trr (by decide +kernel) c2341trl_closed c2341trr_closed
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 17845447387
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbff2f0fbcf203c8cf23fcbc32ff300310f300003333ccc3f33f32
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3ff3cc333fccfffef3f8ffef0cfff3
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 17845447467
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc0f233fbcfefff003100003fc3ff3c32
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 17845447487
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffc00c43fc0000cfcf3f0ffc
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f8c3f
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 17845447527
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3ff3cfc33fcccffe33fbcfefffbff3
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 17845447567
noncomputable def c2346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfc00003c033f03fc
noncomputable def c2346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0fbcf2f0cbf3203c83f2
noncomputable def c2346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2346tll c2346tlr
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3fffbcfe0ff8ffef0ccc3f
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346tll_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tll.values = true := by
  decide +kernel
theorem c2346tlr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tlr.values = true := by
  decide +kernel
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2346tll c2346tlr (by decide +kernel) c2346tll_closed c2346tlr_closed
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 17845447587
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0f8031f0c80f20ff0ffc0000cfcf3f3ffc
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcffff0cc3f3f3f8ffefff8c3f
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 17877447227
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc300c0cf03330000030000c000c0
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8f31fcc7c31fc3003130c4331
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33333bccef0cff0e03cbcf2f0380ce
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 17877447327
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff03bc3330fc031f0c8c0c000000cf0300f2
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 17877447367
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8032f0cbc0c000000c3030031
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc33303bc0e30ccc3f
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 17877447447
noncomputable def c2351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c000030030f033c
noncomputable def c2351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbff133c7cf13fc7c32
noncomputable def c2351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2351tll c2351tlr
noncomputable def c2351trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff3bc33fccc3cefc38ccef338fce
noncomputable def c2351trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2351trl c2351trr
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tll_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tll.values = true := by
  decide +kernel
theorem c2351tlr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tlr.values = true := by
  decide +kernel
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2351tll c2351tlr (by decide +kernel) c2351tll_closed c2351tlr_closed
theorem c2351trl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351trl.values = true := by
  decide +kernel
theorem c2351trr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351trr.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2351trl c2351trr (by decide +kernel) c2351trl_closed c2351trr_closed
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 17877447527
noncomputable def c2352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00003c030f0f3c
noncomputable def c2352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fcc80310ff0ffcfff0331
noncomputable def c2352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2352tll c2352tlr
noncomputable def c2352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccfcceffcbc0efc3bfce
noncomputable def c2352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2352trl c2352trr
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352tll_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tll.values = true := by
  decide +kernel
theorem c2352tlr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tlr.values = true := by
  decide +kernel
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2352tll c2352tlr (by decide +kernel) c2352tll_closed c2352tlr_closed
theorem c2352trl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352trl.values = true := by
  decide +kernel
theorem c2352trr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352trr.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2352trl c2352trr (by decide +kernel) c2352trl_closed c2352trr_closed
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 17877447567
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bf0e03cbc32fccbcf2fcf033c3cf0c3c0000300f0f0031
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffcf330ffc33333bccefccfc3f
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 17893503207
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3303cbc3e30fcc0df0340310003c000037c32
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 17893519207
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff00ffc3ef0ccc3ff0cbc0d30c80310003c0030340f2
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 17893599207
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef0cc0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 17909447227
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb031f0cbccc000300c3330031
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3333cbcf2f0f8c3f
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 17909447327
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbf3203c80313f33fccf0c8ccc3c33f0cf0300000030c0c0c33ccc
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3fffbc3efcfbcfef0ccc3f
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 17909447367
noncomputable def c2359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310f30fccff30ccc00000c00333ccc
noncomputable def c2359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effcbc3e0cf80f2f0c8332fccbcf2
noncomputable def c2359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2359tll c2359tlr
noncomputable def c2359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfffe33fbcfe3ffbc33
noncomputable def c2359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f30ffc3f3cfccff
noncomputable def c2359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2359trl c2359trr
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2359t⟩
theorem c2359tll_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tll.values = true := by
  decide +kernel
theorem c2359tlr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tlr.values = true := by
  decide +kernel
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2359tll c2359tlr (by decide +kernel) c2359tll_closed c2359tlr_closed
theorem c2359trl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359trl.values = true := by
  decide +kernel
theorem c2359trr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359trr.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2359trl c2359trr (by decide +kernel) c2359trl_closed c2359trr_closed
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 17909447527
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcfc33f3fbffefccfc3f
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 17909447567
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83f2ffc80f2f0cbf32f3c80313ff3ffcf3f00000f00cfc0ff0331
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3fffbcfe0ff8ffef0ccc3f
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 17992695207
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c0fcc00d003c830ce000c4f03100003c0000c000000d
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 17992783207
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f403d3fc7ff1c0f7cf103c4cf130c4000c000031f0c43f1
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffc0330fccff3f3bcce0f380ce03c83f2333bfce
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 18005447227
noncomputable def c2364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33030cc033303c0c0c0300c0c003303c30000c030300c30000000c0003c000f300000c0
noncomputable def c2364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3313f0c7fc31030c4f031fc0c7cc31000c4f30cfcc33c30cf3030030c0cc33c031
noncomputable def c2364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c2364tll c2364tlr
noncomputable def c2364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3383cce3f33bf0ce0c338f0ce03338fcf2fc3c80cf2003c833313ccc7f3313c3cbfcf2
noncomputable def c2364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fff0fc333ffc0fffcc30c0fc3c3ffc30ff3033c30ffc03fc00cfc033cc0cfcc3
noncomputable def c2364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c2364trl c2364trr
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0x3f3c3f00), c2364t⟩
theorem c2364tll_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tll.values = true := by
  decide +kernel
theorem c2364tlr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tlr.values = true := by
  decide +kernel
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c2364tll c2364tlr (by decide +kernel) c2364tll_closed c2364tlr_closed
theorem c2364trl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trl.values = true := by
  decide +kernel
theorem c2364trr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trr.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c2364trl c2364trr (by decide +kernel) c2364trl_closed c2364trr_closed
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 18005447247
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c803f2303c7f031003c7c0f1000c4f30cfcc30030c00003c0000cc30f031
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0c0fcf03f0c3fff0ce3c00c30ce3cfcbf3f23c33bf003
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 18005447267
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f003c830ce3c00c003100003c00000c30f031
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 18005447287
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c303f0c33800033c00c00313c0c4000c00003c00000c3000f2
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 18005447327
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c7ccc000c300031f3003c30000003c00003003c0c0
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f00cf3030c0fc3cce3ccc400f20c338f003
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 18005447347
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4030c000c4f031f0c03c0c000003c000f3003ccc0
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f00cf3030c0fc3cce3ccc400f20c338f003
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 18005447367
noncomputable def c2370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303000cc03330000030000c030c0
noncomputable def c2370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c7f0c0c3330c3c30031
noncomputable def c2370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2370tll c2370tlr
noncomputable def c2370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338c0ef0380f200c8c32f0c800e
noncomputable def c2370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fcf03f338c03f00ff03
noncomputable def c2370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2370trl c2370trr
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2370t⟩
theorem c2370tll_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tll.values = true := by
  decide +kernel
theorem c2370tlr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tlr.values = true := by
  decide +kernel
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2370tll c2370tlr (by decide +kernel) c2370tll_closed c2370tlr_closed
theorem c2370trl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370trl.values = true := by
  decide +kernel
theorem c2370trr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370trr.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2370trl c2370trr (by decide +kernel) c2370trl_closed c2370trr_closed
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 18005447387
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f3100c4f0cfc30c310c330c0c0303000003000cc0330c
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fcf3f00fff03f30cc3ff00c003300ccce03c80cef338f03
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 18005447447
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc313f0c4033c000c4f03103c03cf0000003c000f3003c3c0
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcf0033f00cff030c3383cce0c3c43cf1003c803ce
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 18005447467
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c800313c0c7f0310ccf0f33c00003c00000cf3f33c
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fff0030c0fcf03f3c33bf0ce3c3cbf0f20c338f003
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 18005447567
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f3100c4f3cfcf0c310cf30c0c0f03000003000cc0333c
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fcccef33bcf203c8cf2033bc03
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 18005447587
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7c313cc40313cf3f3c30c433c00f303ccc00000c000300c30333c
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3cfcc3ff0fff3f330ff03030fcce0338ccef00fcc3
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 18008663207
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c803f23cc34030d0cc37f30d303c7f031003c4003100003c0003c0c7c0f1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0c0fcf03f0c3fff0ce3c00c30ce3cfcbf3f23c33bf003
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 18008671207
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f003c830ce3c00cf03100003c000000c4030d
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 18008695207
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7ccc0000c4f031f3003c30000003c00003003c0c0
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f00cf3030c0fc3cce00c3400f20c338f003
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 18008703207
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c400313c0c40c31f0c03c0c000003c000f3003ccc0
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f00cf3030c0fc3cce00c3400f20c338f003
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 18008719207
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc313f0c7ccc0000c4f03100c03c30000003c000f3003c0c0
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcfc033cc0c303f0f338f00300c3400f20c3380c03
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 18008735207
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc00f20c338f003000c4f03100003c0000c300033d
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 18008751207
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8333d3ccf7f33d3c0c7f03100003c000000c4033d
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fff0030c0fcf03f3c33bf0ce3c3cbf0f20c338f003
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 18011847247
noncomputable def c2383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c0c4c31f0c700ccc333000003000c300031
noncomputable def c2383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203cbc320ccb03203c403230cb332
noncomputable def c2383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2383tll c2383tlr
noncomputable def c2383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecc38f0efc38c0ef03800e0fcb3f2c03830e
noncomputable def c2383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfccff30ffc3f3cfff03330fc03f338c033c0fcc3
noncomputable def c2383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2383trl c2383trr
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2383t⟩
theorem c2383tll_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tll.values = true := by
  decide +kernel
theorem c2383tlr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tlr.values = true := by
  decide +kernel
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2383tll c2383tlr (by decide +kernel) c2383tll_closed c2383tlr_closed
theorem c2383trl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383trl.values = true := by
  decide +kernel
theorem c2383trr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383trr.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2383trl c2383trr (by decide +kernel) c2383trl_closed c2383trr_closed
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 18015047247
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c00c703103030c00003000cc0300c
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cbf310cc73313cc40f1
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f00c303cc0cccecfc80cec33bcce
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffccfcf3ffcffc3f330fcc330fc33f
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 18015047447
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3cd8b5da3b015c2d768ec0570000a3b0f3601768ec057005da3b015e016bb383cf8b5aece015e000bb3800000000400f3600001003cf805aece015e2d6bb38
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b88ad6b5d9002a05db7c66c8816b5d9ae2205ad7666c8ad6b5d901e6000b6c66c8800b5d900000008a06b88800058900016ddb686b88800b5d9
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1122876280) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aedbf4e0000bb6fd58f362d6b7460570b5add18003805bf4e0570002dd18f36016b746002ab5db7c400000453820001bb6ce0815c016b746
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa805bc7b002abb6f1ec00a816ee63002ab5bb98c003db769ef00016dfaa7c079ad6ee3301e6000182c003800299700002dfaa7c079aedb65b
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95937539) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32662580721) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x176d805bb6ecb5d80bb2d6b02d6002c0010000), (unpackWindows 6 3 5 0x15c001501e679b00038000), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1122876280) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95937539) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32662580721) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 18021447327
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f33f80f203fbcfe30c7c0c00c400c00030003033c31
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 18024783207
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f7c310fc4031000300030c4c3d
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffcfef00c0fe03c83f233f8c3f
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 18037447227
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c0fcf031003c830fe0033003cc00003c000000300031
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 18037447267
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de000ae8407789aaba100000008a04ef400579543bd0d55e5500005eaa2813bd001355200000af55400000abd55000000af981c00000000400ef400001000000abe6070ef4354d548
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de2bd50ac077aaf542b000e0009e5c0083557ae601de000102c003deaa7977a24a6a9b79e8900026de7a2426a9b780038057cbe00000114e080005545382000ed55f2f80080057ae6
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32121727905) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd55c02baaf515ead534026deaa535426a80010000), (unpackWindows 4 3 5 0x1de77a00038000), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32121727905) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 18037447287
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30fe3c00c303f000c4f03100003c00000f3000f2
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 18037447327
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c403cc000c4f03103c03cf0000003c000f3003c3c0
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f00cff030c0fc3cfe3fcc400f20c3f8f003
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 18037447347
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00cf0303ccc0f0f03c30000003c000f3003cf00
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c400313c0c7ccccf0c33cf0cf033003cc
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00c3cfe3c00c0cf203cc4ff31003c830fe
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3c3f0ccfcf3c33fc0cf0c33f30c303f
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 18037447367
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c03330c03030c00003000cc003c0
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403130c7c31cf30fcc3333ccc0f33fcc
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf80f20cf8f3e0cc8f32fcc4c32f0cbf32
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfc3ff0cc3ffc0ccc333fbcfef00fcc3
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 18037447387
noncomputable def c2394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0f033c0c0300c00003000cc030c0
noncomputable def c2394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4c31f0c7fcc0f333cc3f30031
noncomputable def c2394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2394tll c2394tlr
noncomputable def c2394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300fc030c0ccfefcc40f203fbcfe
noncomputable def c2394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfffc3330fcc33f0cc3f
noncomputable def c2394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2394trl c2394trr
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2394t⟩
theorem c2394tll_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tll.values = true := by
  decide +kernel
theorem c2394tlr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tlr.values = true := by
  decide +kernel
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2394tll c2394tlr (by decide +kernel) c2394tll_closed c2394tlr_closed
theorem c2394trl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394trl.values = true := by
  decide +kernel
theorem c2394trr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394trr.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2394trl c2394trr (by decide +kernel) c2394trl_closed c2394trr_closed
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 18037447467
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f003c830fe3c00c003100003c00000ff0f031
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 18037447487
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c800313c0c7f0310cff0f3fc00003c00000ff3f3fc
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffc00c303f3c3fbf0fe3c00cf03f
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 18037447567
noncomputable def c2397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcc3003c00003000cc033c0
noncomputable def c2397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f31fcc40f230c7c313ff3ffc00c4331
noncomputable def c2397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2397tll c2397tlr
noncomputable def c2397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3fe3ffbffe03f8cfe0fc8ff2ffcbcfe
noncomputable def c2397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3ff30ffc330fff3f
noncomputable def c2397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2397trl c2397trr
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397tll_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tll.values = true := by
  decide +kernel
theorem c2397tlr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tlr.values = true := by
  decide +kernel
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2397tll c2397tlr (by decide +kernel) c2397tll_closed c2397tlr_closed
theorem c2397trl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397trl.values = true := by
  decide +kernel
theorem c2397trr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397trr.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2397trl c2397trr (by decide +kernel) c2397trl_closed c2397trr_closed
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 18037447587
noncomputable def c2398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303cccf00fcc3003c00003000cc033c0
noncomputable def c2398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f31f0c43313cc4031cff0ffcfff0c31
noncomputable def c2398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2398tll c2398tlr
noncomputable def c2398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330fcc30f0fc0303f8cfef3fbf03
noncomputable def c2398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f30ffc3f3cfccff
noncomputable def c2398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2398trl c2398trr
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398tll_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tll.values = true := by
  decide +kernel
theorem c2398tlr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tlr.values = true := by
  decide +kernel
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2398tll c2398tlr (by decide +kernel) c2398tll_closed c2398tlr_closed
theorem c2398trl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398trl.values = true := by
  decide +kernel
theorem c2398trr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398trr.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2398trl c2398trr (by decide +kernel) c2398trl_closed c2398trr_closed
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 18040663207
noncomputable def c2399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c2399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2ff340f2c3cb3cd03370cd0f34fcd
noncomputable def c2399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2399tll c2399tlr
noncomputable def c2399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c2399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f3ffbffef00fc3f
noncomputable def c2399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2399trl c2399trr
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399tll_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tll.values = true := by
  decide +kernel
theorem c2399tlr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tlr.values = true := by
  decide +kernel
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2399tll c2399tlr (by decide +kernel) c2399tll_closed c2399tlr_closed
theorem c2399trl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399trl.values = true := by
  decide +kernel
theorem c2399trr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399trr.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2399trl c2399trr (by decide +kernel) c2399trl_closed c2399trr_closed
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 18040671207
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc80feff343cd3f340f23fc7c310fc4031000300030c7ff1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefff83fe33fbcfecffbc03
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 18040679207
noncomputable def c2401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c2401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233cbcf20fc80f2cf34fcdff370f2
noncomputable def c2401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2401tll c2401tlr
noncomputable def c2401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3fe3ffbffe33fbcfeffc80fec3f83fe
noncomputable def c2401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2401trl c2401trr
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401tll_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tll.values = true := by
  decide +kernel
theorem c2401tlr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tlr.values = true := by
  decide +kernel
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2401tll c2401tlr (by decide +kernel) c2401tll_closed c2401tlr_closed
theorem c2401trl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trl.values = true := by
  decide +kernel
theorem c2401trr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trr.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2401trl c2401trr (by decide +kernel) c2401trl_closed c2401trr_closed
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 18040695207
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c400313c0c40c3103c03cf0000003c000f3003c3c0
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3f00cff030c0fc3cfe00f3400f20c3f8f003
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 18040743207
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7c310fc4031000300030c7c3d
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff3fbc030fc80fe33f8c3f
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 18040751207
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83fd3ff7ffd30c7c31000300000c43f1
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc0333fbcfe3ff8c3f
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 18040759207
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83fd3ff7ffd30c7c31000300000c43f1
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f03f8cfef3fbc3f
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 18040783207
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83fd3ff7ffd30c7c31000300000c43f1
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f03f8cfef3fbc3f
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 18040791207
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc80fe3ff7ffd03cbc310fc4031000300030c43fd
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc03f3f83fe3ff8c3f
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 18043847207
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83f203f8cfe30c7c31000300000c40f2
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f3ffbffef00fc3f
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 18047047207
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c30fe3c3fbf0fe3c0c7f03100003c000000c400f2
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0ff0c0fcf03ffc0fff0ff
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 18325447227
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c3330000030000c030c0
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330ffc033cc40f2033bf03
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 18328647227
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f0c00c70c00003000cc00c0c
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330ffc033cc40f2033bf03
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 18335047227
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f0c00c70c00003000cc00c0c
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fc30303c80cef00ff03
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 18357447227
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c0c3c30031c3003c00003000cc033c0
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033cc40f203fbf03
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
