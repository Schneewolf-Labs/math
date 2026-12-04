import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3315M : Machine 4 := unpackMachine4 16428941597
noncomputable def c3315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff7f3fdfc3f403fd0cff7f03d0c3f400f1000c030fc03fc4f0fd
noncomputable def c3315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf0333c3fc03ff0c0f833fe0fff4fffdffff43ffe
noncomputable def c3315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3315tl c3315tr
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3315t⟩
theorem c3315tl_closed : every (GhostNGram.checkLocal c3315M c3315S 2) c3315tl.values = true := by
  decide +kernel
theorem c3315tr_closed : every (GhostNGram.checkLocal c3315M c3315S 2) c3315tr.values = true := by
  decide +kernel
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 2) c3315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3315tl c3315tr (by decide +kernel) c3315tl_closed c3315tr_closed
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 16428957597
noncomputable def c3316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30fbc3303c403033f0cfd
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3316t⟩
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  decide +kernel
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 17708965597
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008cf1f3c7cfc00c303033f00f1
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc33f0f8cfef3fbc3f
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 17709125597
noncomputable def c3318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0f1300b03100c0cfcf3f00f1
noncomputable def c3318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef0cc3ff
noncomputable def c3318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3318tl c3318tr
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3318t⟩
theorem c3318tl_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tl.values = true := by
  decide +kernel
theorem c3318tr_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tr.values = true := by
  decide +kernel
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3318tl c3318tr (by decide +kernel) c3318tl_closed c3318tr_closed
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 17709285597
noncomputable def c3319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008002c0080f100c0cfcf3f30f1
noncomputable def c3319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef0cc3ff
noncomputable def c3319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3319tl c3319tr
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3319t⟩
theorem c3319tl_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tl.values = true := by
  decide +kernel
theorem c3319tr_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tr.values = true := by
  decide +kernel
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3319tl c3319tr (by decide +kernel) c3319tl_closed c3319tr_closed
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 17709765597
noncomputable def c3320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c7c0230f8cfc00c0c3cf0f3cfc
noncomputable def c3320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3fbc33f0fccff
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3320t⟩
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tl.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tr.values = true := by
  decide +kernel
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 17710085597
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3fff0fbc0230fbcfc00c0cfc03c4cfe
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 17710245597
noncomputable def c3322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc3330fc3ff33fbc0230fbcfc00c0cfc03c7cfe
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3322t⟩
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  decide +kernel
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 17710725597
noncomputable def c3323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30f80f1f0cbcfc00c0cfcf0c4cfe
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3323t⟩
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  decide +kernel
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 17710885597
noncomputable def c3324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3fbc330fffc3230fbcfc00c0cfc03c4cfe
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3324t⟩
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  decide +kernel
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 17711045597
noncomputable def c3325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3fbc330fffc3230fbcfc00c0cfc03c4cfe
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3325t⟩
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  decide +kernel
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 17711365597
noncomputable def c3326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3fbc330fffc3230fbcfc00c0cfc03c4cfe
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3326t⟩
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  decide +kernel
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 17711685597
noncomputable def c3327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3fbc330fffc3230fbcfc00c0cfc03c4cfe
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3327t⟩
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  decide +kernel
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 17711845597
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfe30fbc3e03c403033f3cfcf0cbcfe
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 18988805597
noncomputable def c3329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ef0cfcfc00c0cfc03c7c3f
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3329t⟩
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  decide +kernel
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 21548805597
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffef0cfcff30f80f10fc4cfc00c03f03ff0cfe
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 22828869597
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8ccd3f34c3e0ff00f100c03f033f03f1
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0ffcff0ffc3f33ffbc3333ccff3
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 24108965597
noncomputable def c3332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10fc4cfc00c03f003f03fc
noncomputable def c3332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f333f8ffef0cfc3f
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3332t⟩
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  decide +kernel
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 24109285597
noncomputable def c3333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffff0ccc3f33fcc3e03f80f100c0cfc0f083fe
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3333t⟩
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  decide +kernel
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 24109445597
noncomputable def c3334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3303fc3c200c0cfc03c4c3e
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3334t⟩
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  decide +kernel
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 24109765597
noncomputable def c3335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30ffff333cfbc33f3cc0f10f08cfc00c03303ff0c3e
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3335t⟩
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  decide +kernel
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 24110085597
noncomputable def c3336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffcccf3ef0cfcf30f080020c08ffc00c0cfc03c4c3e
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3336t⟩
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  decide +kernel
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 24110245597
noncomputable def c3337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83c230f8f3e3ff00f100c00f033f03f1
noncomputable def c3337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3fff3cfff3f0cc333fccfc3f
noncomputable def c3337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3337tl c3337tr
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3337t⟩
theorem c3337tl_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337tl.values = true := by
  decide +kernel
theorem c3337tr_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337tr.values = true := by
  decide +kernel
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3337tl c3337tr (by decide +kernel) c3337tl_closed c3337tr_closed
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 24110565597
noncomputable def c3338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3ef0cc0f100c0cfc3ff03f2
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3338t⟩
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  decide +kernel
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 24110885597
noncomputable def c3339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffffff0cfc3ff3fcc3e33f80f100c0cfc0fc8ffe
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3339t⟩
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  decide +kernel
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 24111045597
noncomputable def c3340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3333fc3ff0fc8c3e00c0cfc03c43fe
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3340t⟩
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  decide +kernel
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 24111365597
noncomputable def c3341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffef0cfcff30f83f10fc8cfc00c03f003c4cfe
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3341t⟩
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  decide +kernel
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 24111525597
noncomputable def c3342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ffbc33f3fc3f230f80f100c0cfc0fc4cfe
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3342t⟩
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  decide +kernel
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 24111685597
noncomputable def c3343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30fbc3303c403033f03f2
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3343t⟩
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  decide +kernel
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 24111845597
noncomputable def c3344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff0fccffef0cfc3f30f83f10fc8cfc00c03f003c4cfe
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3344t⟩
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  decide +kernel
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 25388805597
noncomputable def c3345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe30f8cfe03c40300fc0cfc0fc7c33
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3345t⟩
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  decide +kernel
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 3692813537
noncomputable def c3346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff13ffc400f1003f300fcf03c403f0f0fc030f0000c30030cc3c0c03c
noncomputable def c3346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cffbf3fe3c0cfc3cd0c0fb30cdf003430cd00f37303e
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3346t⟩
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tl.values = true := by
  decide +kernel
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tr.values = true := by
  decide +kernel
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 16492813537
noncomputable def c3347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03cfc3f3f003fc3f0f000fc030f0000c3c0303c3c033f0
noncomputable def c3347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffcf3ff0c3fcf0ff00ffc303f3c0fc300f3c03c003f003fc
noncomputable def c3347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3347tll c3347tlr
noncomputable def c3347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf340fcd00f3433cd3cf3430cd3c3340ff13c3c7f0f1fc037f0cd
noncomputable def c3347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf033fc0ccf0fffc0f833fe3ff37ffcd0c0f83ffe
noncomputable def c3347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3347trl c3347trr
noncomputable def c3347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3347tl c3347tr
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3347t⟩
theorem c3347tll_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tll.values = true := by
  decide +kernel
theorem c3347tlr_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tlr.values = true := by
  decide +kernel
theorem c3347tl_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3347tll c3347tlr (by decide +kernel) c3347tll_closed c3347tlr_closed
theorem c3347trl_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347trl.values = true := by
  decide +kernel
theorem c3347trr_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347trr.values = true := by
  decide +kernel
theorem c3347tr_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3347trl c3347trr (by decide +kernel) c3347trl_closed c3347trr_closed
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3347tl c3347tr (by decide +kernel) c3347tl_closed c3347tr_closed
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 17772813537
noncomputable def c3348tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2386b9dd5800a00d9d92384d9dd588639eb6d4057cd9dd5815fae77560002b9d12800500d64e23a0000d1c0000000c00538000d1c00036744a1f8e7adb50
noncomputable def c3348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xc5010009d11405f8c035ba0164ae7add00167ad99086300d6e82350d9eb74164367add1f5a7ae76c7d600d9db215803676c8569eb9db2352b9eb74
noncomputable def c3348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 712697700) c3348tll c3348tlr
noncomputable def c3348trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1400090e7e30004cd857eb6d68d15f35b5a36384d6d68d8e1adb5a3401677647d7e39dd5215f8c01e84d000ad9285401401ce25863007a13618e775485
noncomputable def c3348trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x15f9eb8e7e3867ae39f8d30001c0c57c03639f8e100d8e7df8eb9e1ae863ae786b9f8cd9e1ae0053677d18016b9df4686336786b8524000703
noncomputable def c3348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144082735926) c3348trl c3348trr
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 14043669) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x9ebae736700d000), (unpackWindows 6 2 6 0x8637e38e115f005000), c3348t⟩
theorem c3348tll_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tll.values = true := by
  decide +kernel
theorem c3348tlr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tlr.values = true := by
  decide +kernel
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 712697700) c3348tll c3348tlr (by decide +kernel) c3348tll_closed c3348tlr_closed
theorem c3348trl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trl.values = true := by
  decide +kernel
theorem c3348trr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trr.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144082735926) c3348trl c3348trr (by decide +kernel) c3348trl_closed c3348trr_closed
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 14043669) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 1133773577
noncomputable def c3349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3f33fc03c433c00c0330c0f333c
noncomputable def c3349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e0308cc23f08f3e
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3349t⟩
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  decide +kernel
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 3692813597
noncomputable def c3350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc337fff103fc4fff1f003700fc003c4c03c000c30030003f3c0f1
noncomputable def c3350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfcc3cc03f3f0fcff3fe3c0cf303ef0f34303e0cff830f3
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3350t⟩
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 2) c3350tl.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 2) c3350tr.values = true := by
  decide +kernel
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 2) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 16492813597
noncomputable def c3351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc00ff0c3fcf0ff000fc303f0c03c000c3c030f00f3c0fc
noncomputable def c3351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf34f0cdfc33403cd03fc7f00d003c4f0f1fc3c430cd
noncomputable def c3351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c3351tll c3351tlr
noncomputable def c3351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccf0f30fff8f033fc0cc303efc0f8ffcd03f343fcdfff3433fe
noncomputable def c3351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcfff3fffccf0fffcfcc0ff300fcc33f33cfcc3ff3
noncomputable def c3351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c3351trl c3351trr
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3351t⟩
theorem c3351tll_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351tll.values = true := by
  decide +kernel
theorem c3351tlr_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351tlr.values = true := by
  decide +kernel
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c3351tll c3351tlr (by decide +kernel) c3351tll_closed c3351tlr_closed
theorem c3351trl_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351trl.values = true := by
  decide +kernel
theorem c3351trr_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351trr.values = true := by
  decide +kernel
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c3351trl c3351trr (by decide +kernel) c3351trl_closed c3351trr_closed
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 2) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 17772813597
noncomputable def c3352tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1f92b8eb6400a8eb8e91f90d8eb647668eb8d70580d8eb64160ae3ad91b9803635c76600d8d71f90000d1c0000000c00538000d1c00a00d8d51b9a3ae35c
noncomputable def c3352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x56eb5e67d7ddad799f456cd5e67d6df8d991d5d7e3664757dd35799f5b7c01e44d75f0079134002ba4a150008d11404000d54a15005007389401636606d
noncomputable def c3352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c3352tll c3352tlr
noncomputable def c3352trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2b8d12b00500d54edf4c00070375fae376b852400070300036344adb7cd8ddae75f36376b8014d8db466df0004cd9d7c001336005ae36d19b7eb8ddae
noncomputable def c3352trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x15bae3666df76b8d99b75f8eb5e4c56cd8d99b7dd363666db7c03579375f00d5e4c56e3adf8f15b00d7e3df74035f8f7dd8eb7e3db7e3ad793
noncomputable def c3352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 372959619) c3352trl c3352trr
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335546638) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x8ebae336300d000), (unpackWindows 6 2 6 0x75f6df7dd15b005000), c3352t⟩
theorem c3352tll_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tll.values = true := by
  decide +kernel
theorem c3352tlr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tlr.values = true := by
  decide +kernel
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c3352tll c3352tlr (by decide +kernel) c3352tll_closed c3352tlr_closed
theorem c3352trl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352trl.values = true := by
  decide +kernel
theorem c3352trr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352trr.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 372959619) c3352trl c3352trr (by decide +kernel) c3352trl_closed c3352trr_closed
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335546638) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 1133781397
noncomputable def c3353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034cf1f3c400d00c40f100c000cc0330f1
noncomputable def c3353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc333008c3ec334ccdf337c3e
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3353t⟩
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  decide +kernel
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 1133781577
noncomputable def c3354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c400f1c00f3f330000f00031cccc3c3300ccc30330000c0033030cc0f330
noncomputable def c3354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c37c30d00c37000d30037030d3f3c43cf1cf3c4ccf1033c70cf1f33c7fcf1
noncomputable def c3354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3354tll c3354tlr
noncomputable def c3354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf34f3cdff3373ccd3f33433cdf33370ccd3333730cdf033430cd033343ccd
noncomputable def c3354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff33ecccf8f33e3c0cfc0c20c0fb00c20c00800c230308333e
noncomputable def c3354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3354trl c3354trr
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3354t⟩
theorem c3354tll_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354tll.values = true := by
  decide +kernel
theorem c3354tlr_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354tlr.values = true := by
  decide +kernel
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3354tll c3354tlr (by decide +kernel) c3354tll_closed c3354tlr_closed
theorem c3354trl_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354trl.values = true := by
  decide +kernel
theorem c3354trr_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354trr.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3354trl c3354trr (by decide +kernel) c3354trl_closed c3354trr_closed
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 2) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 8814261217
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0c003100c303030c00f1
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3ef0cc00ff334c0203370cd3334c3e
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 1135381337
noncomputable def c3356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300310033300cc000c4c330000c00330c0cc3c330
noncomputable def c3356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c3356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3356tll c3356tlr
noncomputable def c3356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3430cd30034c0cdf033730cd
noncomputable def c3356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ccf0333c3ccf33e0c0f8333ecccfbf33e
noncomputable def c3356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c3356trl c3356trr
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3356t⟩
theorem c3356tll_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tll.values = true := by
  decide +kernel
theorem c3356tlr_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tlr.values = true := by
  decide +kernel
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3356tll c3356tlr (by decide +kernel) c3356tll_closed c3356tlr_closed
theorem c3356trl_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356trl.values = true := by
  decide +kernel
theorem c3356trr_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356trr.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c3356trl c3356trr (by decide +kernel) c3356trl_closed c3356trr_closed
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 1135381377
noncomputable def c3357tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28009e3592b10bd64f405e0000f250000000ca0400042f5915c3f80003c955879e17af02f3c0000a05fcf000781400000000600bcf0007814000a785ebc1fcf0000281
noncomputable def c3357tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a000120f0fd8000483561e000367805e00f0bfac3f803c2fe95878009e6de78a0000e0812500f0c5d0024785d5555891e17555c49403c3174002800068e
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520072091585) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 12 3 5 0x7f3c5e7b0fe00bc92b0ac480092b0fc49409280028000), c3357t⟩
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 2) c3357tl.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 2) c3357tr.values = true := by
  decide +kernel
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 2) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520072091585) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 1135381397
noncomputable def c3358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf1003c700f1033c40031000c000ccc03330031
noncomputable def c3358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cdc0034c00d30334fcf1f33c43cf1cf3c7fcf1
noncomputable def c3358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c3358tll c3358tlr
noncomputable def c3358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333e0c0c8303e0ccf8f3cdcc33433cdccf37f3cd
noncomputable def c3358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cfc3333c3cf0333fccf8f03300cccc333
noncomputable def c3358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c3358trl c3358trr
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3358t⟩
theorem c3358tll_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tll.values = true := by
  decide +kernel
theorem c3358tlr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tlr.values = true := by
  decide +kernel
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c3358tll c3358tlr (by decide +kernel) c3358tll_closed c3358tlr_closed
theorem c3358trl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trl.values = true := by
  decide +kernel
theorem c3358trr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trr.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c3358trl c3358trr (by decide +kernel) c3358trl_closed c3358trr_closed
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 8815861217
noncomputable def c3359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c70031003c4c330000c00330c0cc3c330
noncomputable def c3359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d3f3c7fcf1c00343cf1c33c4ccf1f33c73cf1
noncomputable def c3359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c3359tll c3359tlr
noncomputable def c3359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cf37f3cd0c0c833cdf033430cdcc33733cd
noncomputable def c3359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033ff0f30033cf033cccf8f33efccf8f0f3
noncomputable def c3359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3359trl c3359trr
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3359t⟩
theorem c3359tll_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tll.values = true := by
  decide +kernel
theorem c3359tlr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tlr.values = true := by
  decide +kernel
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c3359tll c3359tlr (by decide +kernel) c3359tll_closed c3359tlr_closed
theorem c3359trl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359trl.values = true := by
  decide +kernel
theorem c3359trr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359trr.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3359trl c3359trr (by decide +kernel) c3359trl_closed c3359trr_closed
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 21612837357
noncomputable def c3360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd30f83f10c34ccd3330fcc00c0cf00fc00f1
noncomputable def c3360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0fff3fc3ff0fcf03f3ffbc3303cfc3f
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3360t⟩
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tl.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tr.values = true := by
  decide +kernel
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 21612837377
noncomputable def c3361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0cf83f133343cd3330fcc00c0cf00fc00f1
noncomputable def c3361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0fff3fc3ff3fcf03f3ffbc3333cfc3f
noncomputable def c3361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3361tl c3361tr
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3361t⟩
theorem c3361tl_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tl.values = true := by
  decide +kernel
theorem c3361tr_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tr.values = true := by
  decide +kernel
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3361tl c3361tr (by decide +kernel) c3361tl_closed c3361tr_closed
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 1132853257
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc3303c40300c30ccd
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 1133013277
noncomputable def c3363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300080c230f80f100c000c0c30ccd
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  decide +kernel
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 1133173277
noncomputable def c3364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0c230f800d00c030c03c4ccd
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  decide +kernel
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 1133813277
noncomputable def c3365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330308ccd3f3430c00c033003c43c2
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  decide +kernel
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 1133973277
noncomputable def c3366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308ccd3f340f100c030c0cc430d
noncomputable def c3366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e0f08fc230fbc33
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3366t⟩
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  decide +kernel
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 1134133277
noncomputable def c3367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf83c230fbc330c08fcd00080f100c030c33340c2
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3367t⟩
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  decide +kernel
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 1134293277
noncomputable def c3368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff30cccf3ef0cff330f08fcd03080f100c030c3334c3e
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  decide +kernel
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 1134613277
noncomputable def c3369tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a201d1b8000059b46b803a23a371300e8cecdc4c0000d9d9c500e88000c24000000006023838000180000004d9c5000051b46b8
noncomputable def c3369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d1c0e73b2d747001cecb4002d1b3b2d000b66cecb5d1c0003a1d03a339d9b8000000032810000da34a040028009b2d
noncomputable def c3369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62426408672) c3369tll c3369tlr
noncomputable def c3369trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d1c4e765b6000b46d16d8002d9b45b6747039d96d8002800058e001c3a369140074ecda4574700000e09d1c00745b6
noncomputable def c3369trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2385ce739db01573b3674e38580739db8e1639ce76e38580039d3001d46ce36800759b38da0156000120c0558e8d9d3
noncomputable def c3369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879087322) c3369trl c3369trr
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000463280941) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x139d873b59b4a36801d27398e73b36746cc039cecd1d1a00240018000), (unpackWindows 5 3 5 0x3a3803a200380028000), c3369t⟩
theorem c3369tll_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369tll.values = true := by
  decide +kernel
theorem c3369tlr_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369tlr.values = true := by
  decide +kernel
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62426408672) c3369tll c3369tlr (by decide +kernel) c3369tll_closed c3369tlr_closed
theorem c3369trl_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369trl.values = true := by
  decide +kernel
theorem c3369trr_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369trr.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879087322) c3369trl c3369trr (by decide +kernel) c3369trl_closed c3369trr_closed
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 2) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000463280941) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 1134773277
noncomputable def c3370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0c30c7c310c3330c00c000cc030f0c
noncomputable def c3370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303cb0f230f80323034ccdf337c32
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3370t⟩
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  decide +kernel
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 1134933277
noncomputable def c3371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8c3e03c40300c30ccd
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3371t⟩
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  decide +kernel
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 1135733277
noncomputable def c3372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f230f8ccd00c030c03c40f2
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3372t⟩
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  decide +kernel
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 1132853337
noncomputable def c3373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff333334fcd00c030c03c4c3e
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3373t⟩
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  decide +kernel
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 1133173357
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73c313f0c7fc31f0c300c31000c0030c30c303c31
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033fcc08303ecc0f83302f03c430cdcc334f302
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 1133333357
noncomputable def c3375tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd3a032810000501eba76400005d36ba764000000000328100000d3aba714000aa000fabc8000000000018000000ae9d018000000000fa714000aaae9babc8
noncomputable def c3375tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x155200007d7500005ae9d5d250000501f57ca900005d3757ca90000500007d25000b9000f5d25000007574e281000003d74e815000006d74e815000b9ae9b5d25
noncomputable def c3375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32825985) c3375tll c3375tlr
noncomputable def c3375trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xb9ae9ba4de015523d74eed6015526d74eed6000b9000fa4de0155200000e9e00005000fa53a015526d74dd75000050000048e00005ae9d048e00005d3aba53a
noncomputable def c3375trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x17296d74daeb000a96d74eac30172900007aeb017293d74daeb2aa5d01eba6bb2aa5dd36ba6bb000aaae9d596a000a9000003832aa5d00000383000a93d74eac3
noncomputable def c3375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730144471402) c3375trl c3375trr
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23442962570613) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xd3abad36ba01ebaae9ba000faae9d5ae9b5000f5ae9d06d74e3d74e6d74d3d74d0000700000), (unpackWindows 5 4 5 0xb901552000aa0000500000), c3375t⟩
theorem c3375tll_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375tll.values = true := by
  decide +kernel
theorem c3375tlr_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375tlr.values = true := by
  decide +kernel
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32825985) c3375tll c3375tlr (by decide +kernel) c3375tll_closed c3375tlr_closed
theorem c3375trl_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375trl.values = true := by
  decide +kernel
theorem c3375trr_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375trr.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730144471402) c3375trl c3375trr (by decide +kernel) c3375trl_closed c3375trr_closed
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 3) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23442962570613) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 1133813357
noncomputable def c3376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc333f340f1333430c00c000c00c4c02
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3376t⟩
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  decide +kernel
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 1133973357
noncomputable def c3377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc333f3400d333403100c030c03c4c02
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3377t⟩
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  decide +kernel
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 1134133357
noncomputable def c3378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020334ccd3f3403100c03300c300f1
noncomputable def c3378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc3300f8c3e3cfbc33
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3378t⟩
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tl.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tr.values = true := by
  decide +kernel
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 1134613357
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 1134773357
noncomputable def c3380tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd603c98f0055c99063c5bd726418f005580f263c000003c9850055c19063c000000006000004190614000126418516f5c19063c
noncomputable def c3380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156c831f040029e4c82d2ade79320b5eb79e4c82d000ac8320b4ab7b20c82d0000c830a040001e4c281000a001e495eb7b20c82d
noncomputable def c3380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3380tll c3380tlr
noncomputable def c3380trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb06416c8002800048e2ade0002a79eb78000a9e5bd6001df24ab7800795501567931f056f59e4c7c10156001df25eb78007955
noncomputable def c3380trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fa80003832ade03c96c9eb780f25b201520000e0deb7c9905b27adf06416c8002c9905b22adf26416c800280f25b2
noncomputable def c3380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736521422258) c3380trl c3380trr
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577781872577) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ca4c841903c98c8300038000), (unpackWindows 6 3 5 0x1eb7956f5bd602ac0028000), c3380t⟩
theorem c3380tll_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tll.values = true := by
  decide +kernel
theorem c3380tlr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tlr.values = true := by
  decide +kernel
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3380tll c3380tlr (by decide +kernel) c3380tll_closed c3380tlr_closed
theorem c3380trl_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380trl.values = true := by
  decide +kernel
theorem c3380trr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380trr.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736521422258) c3380trl c3380trr (by decide +kernel) c3380trl_closed c3380trr_closed
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577781872577) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 1134933357
noncomputable def c3381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd603d20f0055d21283c5bd7484a0f005580f483c000003d1850055ca1283c000000006000004a12614000148498516f5ca1283c
noncomputable def c3381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ade001e9740029e9092d2ade7a424b5eb79e9092d000b09424b4ab7c25092d00010930a040001e8c281000a001e895eb7c25092d
noncomputable def c3381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3381tll c3381tlr
noncomputable def c3381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7adf4849708ab7ca125c27adf2849708ab7d2125c2000b28496c8002d2125b2000a0001238ab78000b9e7ade0002e7800280f45b2
noncomputable def c3381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fb80003830156001df496f580077d201520000e0c0559e907ca7ade03d1708055c2507ca5bd70941f296f59e907ca
noncomputable def c3381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736453674434) c3381trl c3381trr
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842239581) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d29094a123d2109400038000), (unpackWindows 6 3 5 0x1eb7956f5bd602ac0028000), c3381t⟩
theorem c3381tll_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tll.values = true := by
  decide +kernel
theorem c3381tlr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tlr.values = true := by
  decide +kernel
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3381tll c3381tlr (by decide +kernel) c3381tll_closed c3381tlr_closed
theorem c3381trl_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381trl.values = true := by
  decide +kernel
theorem c3381trr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381trr.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736453674434) c3381trl c3381trr (by decide +kernel) c3381trl_closed c3381trr_closed
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842239581) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 1135093357
noncomputable def c3382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8ccd3f3403100c030c03c4f32
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  decide +kernel
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 1135413357
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0cc40f133343cc00c030c0330031
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3cc8cf23fc8f3e
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 1135573357
noncomputable def c3384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0ccfcd0334ccd00c40300cc030c03c4c32
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3384t⟩
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  decide +kernel
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 1133013377
noncomputable def c3385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccccd3f3430c00c033003c4002
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  decide +kernel
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 1133173377
noncomputable def c3386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4030c03c30033100cc03330000c030300f0c03f30
noncomputable def c3386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334c0cd0c3340ccd30c34cf0d033c4c00d3303400cd
noncomputable def c3386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3386tll c3386tlr
noncomputable def c3386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f83cc20cf083fc20ff340c0230f3433cd33f3430c2
noncomputable def c3386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33f0ccf3330ccf83f3e3c0ccff33
noncomputable def c3386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c3386trl c3386trr
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c3386t⟩
theorem c3386tll_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386tll.values = true := by
  decide +kernel
theorem c3386tlr_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386tlr.values = true := by
  decide +kernel
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3386tll c3386tlr (by decide +kernel) c3386tll_closed c3386tlr_closed
theorem c3386trl_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386trl.values = true := by
  decide +kernel
theorem c3386trr_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386trr.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c3386trl c3386trr (by decide +kernel) c3386trl_closed c3386trr_closed
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 1133493377
noncomputable def c3387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff30ccc033f0cff3330f8fcd00080f100c030c3334f3e
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3387t⟩
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  decide +kernel
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 1133813377
noncomputable def c3388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd00080f100c030c3334c3e
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3388t⟩
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  decide +kernel
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 1133973377
noncomputable def c3389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3c08c3ef0cc0023334fcd03c40300c300310034c02
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  decide +kernel
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 1134133377
noncomputable def c3390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd00080f100c030c3334c3e
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  decide +kernel
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 1134293377
noncomputable def c3391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333cf8033fcccfcd00080f100c030c3334c3e
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  decide +kernel
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 1134613377
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e00c8c3ef0ccccd03c40cd3cc003030c03300c30fcd
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 1134773377
noncomputable def c3393t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c0cc30cd030c8f0f20ccc400f1000c0f00c00c33f00d
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c3393t⟩
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 2) c3393t.values = true := by
  decide +kernel
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 1134933377
noncomputable def c3394tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a74fd6501db5aead300000003281000a00274b4076813ab4c00000000600000013a8140001a7eac70076a6bab4c
noncomputable def c3394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b660003a980003f56382000a0001638ed9d6b5d753b6600275d4ed98135d753b669ad75d40002750382
noncomputable def c3394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1031077221) c3394tll c3394tlr
noncomputable def c3394trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76d74f9ea000fa7e9b6807680099ea01da9d3e7a8ed9d6baebe000f5d5b2d8ed9813aebe3b669aebaf8003813a6c2
noncomputable def c3394trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cfb5ad6badb3e8135aeb6cfa9ad6bac07cd6ba7db6cfa000120c07c813a7db01f29ae9f6db3e8009aeb
noncomputable def c3394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c3394trl c3394trr
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980774070) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ae935d69fa02755ad535a8135ae9e9d3c0048000), (unpackWindows 5 3 5 0x1db301da001c0028000), c3394t⟩
theorem c3394tll_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394tll.values = true := by
  decide +kernel
theorem c3394tlr_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394tlr.values = true := by
  decide +kernel
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1031077221) c3394tll c3394tlr (by decide +kernel) c3394tll_closed c3394tlr_closed
theorem c3394trl_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394trl.values = true := by
  decide +kernel
theorem c3394trr_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394trr.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c3394trl c3394trr (by decide +kernel) c3394trl_closed c3394trr_closed
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980774070) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 1135093377
noncomputable def c3395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333cf8c333ccc0323334fcd03c40300cc030c0334c3e
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3395t⟩
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  decide +kernel
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 1135573377
noncomputable def c3396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd00c80f100c030c3334c3e
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  decide +kernel
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 1135733377
noncomputable def c3397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3303c8fcd00c80f100c030c33343f2
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  decide +kernel
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 1132853397
noncomputable def c3398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff300cfc33fcccfcd30f80f100c030c3334f3e
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3398t⟩
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  decide +kernel
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 1132853437
noncomputable def c3399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8fcd30fbc33333433c03c4cf000c03303fc03cd
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  decide +kernel
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 1132853457
noncomputable def c3400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc333337ccd30f80f133c4f3c00c033cfcf3cf1
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3400t⟩
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  decide +kernel
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 1133013477
noncomputable def c3401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c3401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f308c3ef0f8c02f3c4ccdf334cc2
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3401t⟩
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  decide +kernel
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 1133173477
noncomputable def c3402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700dcc340cd3cc033c00c0c300cc00f1
noncomputable def c3402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33f08c3ecf34fcd3308f3e
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  decide +kernel
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 1133813477
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c333308c3e03c40300cf0ccd
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 1133973477
noncomputable def c3404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf333308ccd3f340f100c033c0c34fc2
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3404t⟩
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  decide +kernel
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 1134133477
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20f34fcd33080f100c03300cf0ccd
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330cf8f3ef0cccf3
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 1134613477
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3333cbccdf0cbcf203c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 1134773477
noncomputable def c3407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcf230fbc323337ccd33c80f1fcf3c310cf003030f3c3c3cf3c0d
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3407t⟩
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  decide +kernel
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 1134933477
noncomputable def c3408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc3333cbcf230f80f13334f3c00c033cfcf3ccd
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3408t⟩
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  decide +kernel
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 1135573477
noncomputable def c3409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8ff230fbc333f34ccd0f3433c00c033003c4cf2
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3409t⟩
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  decide +kernel
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 1132853497
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccf3ef0cccf33f34ccd0f3433c00c033003c4c3e
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 3692853537
noncomputable def c3411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1535836aa00549e0daa853d27836aa000000f0694000000006000001e0d1800001583460000036b0694
noncomputable def c3411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb06d609400041a3281000a001e095e9536b06bc2a5403c1af1e9500f06bc2a54dac1af00000003281
noncomputable def c3411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440112237224) c3411tll c3411tlr
noncomputable def c3411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5835238002800048e000a7835239e9541b57c12a54001df05e9500077c12a5506d5f052a7800784d
noncomputable def c3411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x53d2dac14dd4f480f05370152dac14dd4f980003834a9e78353592a7d60d4d601520000e0c05480f0537
noncomputable def c3411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281913522590) c3411trl c3411trr
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281982421029) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x106d5b5800f0ac1a78340038000), (unpackWindows 7 3 5 0x953de95152a53d202a40028000), c3411t⟩
theorem c3411tll_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411tll.values = true := by
  decide +kernel
theorem c3411tlr_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411tlr.values = true := by
  decide +kernel
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440112237224) c3411tll c3411tlr (by decide +kernel) c3411tll_closed c3411tlr_closed
theorem c3411trl_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411trl.values = true := by
  decide +kernel
theorem c3411trr_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411trr.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281913522590) c3411trl c3411trr (by decide +kernel) c3411trl_closed c3411trr_closed
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 2) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281982421029) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 16492853537
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040004de328101527a3f2d0054ab2acb40152fcab2d0a9680f47c4000b95666900003f33794000003d1e500001e8f18000000000600000666f1800000accde50002d1f99a4
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152fccdafc05480f46bf6c6e0000e0d2d88000b9e01520000e0c054ab336bf000b99bd2392d88007a5d000a0001238a96d1f954d000a001e894a96e55954d2a5a001e3440029e8f48e
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85865089) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147e72ac80f47e66acccf47e66f7e54aca80038000), (unpackWindows 5 3 5 0x25b12a5a02a40028000), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 2) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 2) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 2) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85865089) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 1132853557
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff333334fcd00c033c03c4c3e
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 1133013577
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccccd3f3433c00c003c03c40c2
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 1133173577
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf333f3430d33340f100c033c00340c2
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 1133333577
noncomputable def c3416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83cd3f340c203c40cd00c03300cf0ccd
noncomputable def c3416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0ccf330cf8f3e30cff33
noncomputable def c3416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3416tl c3416tr
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416tl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tl.values = true := by
  decide +kernel
theorem c3416tr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tr.values = true := by
  decide +kernel
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3416tl c3416tr (by decide +kernel) c3416tl_closed c3416tr_closed
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 1133813577
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccccd3f3433c00c033003c40c2
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 1133973577
noncomputable def c3418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3f08c3ef0cc0c23334fcd03c40300cf03310c34cc2
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3418t⟩
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  decide +kernel
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 1134133577
noncomputable def c3419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330c08fcd00080f100c033c33340c2
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3419t⟩
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  decide +kernel
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 1134293577
noncomputable def c3420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcc3333cfbc33fcccfcd03080f100c033c3334c3e
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3420t⟩
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  decide +kernel
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 1134773577
noncomputable def c3421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc333334c0d3c3433c00c003c03c4fcd
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3421t⟩
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  decide +kernel
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 1134933577
noncomputable def c3422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd03c80f100c033c3334c3e
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  decide +kernel
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 1135733577
noncomputable def c3423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccfcd03c80f100c033c33343f2
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  decide +kernel
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 3692853597
noncomputable def c3424tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04b3536b06bc7cd4dac1af0b3500f06bc0000000060000000f06940000dac1a51f3500f06bc
noncomputable def c3424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a9f06d61366a7800784d000b06d6134b3541b57c1000a001e094b3500077c17cd4001df05f3541b57c1
noncomputable def c3424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68842113) c3424tll c3424tlr
noncomputable def c3424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7834e0c054800038353e60000e0e6a79e0d9d69a9e00026780029e0d99e000b583667a6a7d60d9d6
noncomputable def c3424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x53e6dac14dd4f980f05370166dac14dd4f9d60daab01667836aad4f99e0daab01675836aac05980f0537
noncomputable def c3424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90231683) c3424trl c3424trr
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x106d5b5800f0ac1a78340038000), (unpackWindows 7 3 5 0xa7cc059cd4f7cd459a80028000), c3424t⟩
theorem c3424tll_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424tll.values = true := by
  decide +kernel
theorem c3424tlr_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424tlr.values = true := by
  decide +kernel
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68842113) c3424tll c3424tlr (by decide +kernel) c3424tll_closed c3424tlr_closed
theorem c3424trl_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424trl.values = true := by
  decide +kernel
theorem c3424trr_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424trr.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90231683) c3424trl c3424trr (by decide +kernel) c3424trl_closed c3424trr_closed
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 2) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 10092853597
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8f0d3334fcd03c43f100c003c0cf0c0d
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf03cfcf33ffbc33fccfff3
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 11372853597
noncomputable def c3426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3f34c3e3cf83f100c033c03c4ccd
noncomputable def c3426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf3f0cff3303cfff3
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tl.values = true := by
  decide +kernel
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tr.values = true := by
  decide +kernel
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 24172853597
noncomputable def c3427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3f34c3e3cf83f100c033c03c4ccd
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cff3303cfff3
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tl.values = true := by
  decide +kernel
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 2413021217
noncomputable def c3428tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a2945400000f451500007a28a04000000328100014528a040002a8a515015d18d1aa00571e346a8015ca8d1aa005700f46a80000000060269b0000180015d4551aa005700076d0
noncomputable def c3428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d15454d000a78d1534002aa8d9b9000a03b66e40029e8d9b9000b1a366e40599e31a250166a8c689405980f1a259a72001e8940599e8aa2501674546894059c631a25
noncomputable def c3428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119909) c3428tll c3428tlr
noncomputable def c3428trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59d1544b6016678d12d805980074b6000b1a29ca800280f472a016603d12da69c800048e000a7a29ca8b3480f4565000b18d1534b348003cd9000a0001238002aa8a72a
noncomputable def c3428trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb34aa318d32cd318c634cb34d1518d32cd31a2a34cb3480f18d32cd278c634cb3480078d32cd27a2a34d3948000383016718d12d805480003832cd20002c7cb34aa8a8d3
noncomputable def c3428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24069227702) c3428trl c3428trr
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715343181) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118d151a1e34a2a803d2318aa313c634544078c68a55147a280038000), (unpackWindows 5 3 5 0x4d39016659a40028000), c3428t⟩
theorem c3428tll_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tll.values = true := by
  decide +kernel
theorem c3428tlr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tlr.values = true := by
  decide +kernel
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119909) c3428tll c3428tlr (by decide +kernel) c3428tll_closed c3428tlr_closed
theorem c3428trl_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428trl.values = true := by
  decide +kernel
theorem c3428trr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428trr.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24069227702) c3428trl c3428trr (by decide +kernel) c3428trl_closed c3428trr_closed
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715343181) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
