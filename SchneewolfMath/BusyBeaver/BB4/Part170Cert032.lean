import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2350M : Machine 4 := unpackMachine4 12302637217
noncomputable def c2350tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4e7601bdf0139dc2f0bb04e76000df0279d80037c04e7637c2ec139dbdf0bb00000000060125380001804e7601c2ec139dddf0bb0
noncomputable def c2350tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x139d8e177c09e7777bdf0139dc2ef7c09e770bbdf0279dbdef7c04e7637bdf0279d8def7c04e76f7bdf0139dddef7c0
noncomputable def c2350tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2722338633664) c2350tlll c2350tllr
noncomputable def c2350tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48e0ccd10000000ca05492800381d001306532c679dde177c04e76f85df0279dbe177c04e77785df00aa48000281
noncomputable def c2350tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9cbdef86d2cf201be1b409c8def86d2cf237be1b4059de0ccd10012f833344059be0ccd10013783334409c806f86d
noncomputable def c2350tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24039705809) c2350tlrl c2350tlrr
noncomputable def c2350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2722352953280) c2350tll c2350tlr
noncomputable def c2350trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e0272f85e1b409cde1786d524a0000e08b3cc2ef86d027377be1b4b3cddef86d02730bbe1b409c8e1786d
noncomputable def c2350trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3cc2f0db2027377c36c8b3cddf0db202730bc36c809cbdf0db22cf201c36c809c8df0db22cf237c36c8b3cbdf0db2
noncomputable def c2350trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42010611122) c2350trll c2350trlr
noncomputable def c2350trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e0ca272a9201c185c00041946170154383289c000328c4830272f83374809cde0cdd20154000120c0004194483
noncomputable def c2350trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c2f06670166f7c199c004ddf0667016777c199c0598df0667000b06526ac002be0ca4f001237c199c004bdf0667
noncomputable def c2350trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98617895) c2350trrl c2350trrr
noncomputable def c2350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42024881618) c2350trl c2350trr
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772219533421) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1785df0b8e1783290bc2ef83df01be001c2177ddef7bde37bc037de0c7c1838300018000), (unpackWindows 9 3 5 0x1679027202cc05515490012a4940028000), c2350t⟩
theorem c2350tlll_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tlll.values = true := by
  decide +kernel
theorem c2350tllr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tllr.values = true := by
  decide +kernel
theorem c2350tll_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2722338633664) c2350tlll c2350tllr (by decide +kernel) c2350tlll_closed c2350tllr_closed
theorem c2350tlrl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tlrl.values = true := by
  decide +kernel
theorem c2350tlrr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tlrr.values = true := by
  decide +kernel
theorem c2350tlr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24039705809) c2350tlrl c2350tlrr (by decide +kernel) c2350tlrl_closed c2350tlrr_closed
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2722352953280) c2350tll c2350tlr (by decide +kernel) c2350tll_closed c2350tlr_closed
theorem c2350trll_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trll.values = true := by
  decide +kernel
theorem c2350trlr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trlr.values = true := by
  decide +kernel
theorem c2350trl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42010611122) c2350trll c2350trlr (by decide +kernel) c2350trll_closed c2350trlr_closed
theorem c2350trrl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trrl.values = true := by
  decide +kernel
theorem c2350trrr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trrr.values = true := by
  decide +kernel
theorem c2350trr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98617895) c2350trrl c2350trrr (by decide +kernel) c2350trrl_closed c2350trrr_closed
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42024881618) c2350trl c2350trr (by decide +kernel) c2350trl_closed c2350trr_closed
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772219533421) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 16142637217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c40f100c3c3030c70f1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff033f0c8c0ef03833f
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 18702637217
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccdf0c40f100c3c3030c70f1
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3fc0cfc3333cfc3f
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 22542637217
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8df23a3e3a4b98815dbf98dfc3a3f537d328003a1d01583a3f49405c8e8f8e98fa60001436fe980002810000000ca0665380001800000000060125380001802b120000a058928003a1d
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcc7c000e74f31bd1facfb000b47eb2cefe980747978dfc00026af31f000aecf0158000120ef988074f3ecc6e002bdd8002800060e624a0000e0bd3280003822e6201d3cf8ac48074797
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270753246201) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x741d1e00280018000), (unpackWindows 14 3 5 0x237f663e8df202e731bdfd3be625cc40561589f4cac4940028000), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270753246201) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 25102637217
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x524a0000e08002800050e001349d2934004ce94a4d00134a52935492800371d0012da4e8d4aa480002810000000060125380001800000000ca040588dcda4d
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9b38ab000ae6d271c00052749a700013a5269c00052949a72a9201b9a5c0003693697000149b520c0004e9348300014a4d20c0550dcd9a7
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014915) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x52949d2949d1cda369300dc37340018000), (unpackWindows 5 3 5 0xaa2a92a4940028000), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014915) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 25102677217
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32303bcfd3ff7ffd03c70f100c3c3030c4cfd
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 782693237
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf300cc00c3c3000330cc
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038cfd30c40f1c3c7cfd
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 782693437
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038cfd30c40f1c3c7cfd
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 782693457
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033f3f70f133f7c3230c4ffcfff03fc00c3c30cff00f1
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 3342701217
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd00f4ff1ffc40fd0fc40f1c3c403100c3c3030c73f1
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc0ccfceff3b00f333bc32303bffdcff4ffd30cbcce
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 4622701217
noncomputable def c2360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc4c3100c0c30f0c00f1
noncomputable def c2360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2360tll c2360tlr
noncomputable def c2360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f380cef0c800e3038cce
noncomputable def c2360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f00cf033003c0cf
noncomputable def c2360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2360trl c2360trr
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tll_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tll.values = true := by
  decide +kernel
theorem c2360tlr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tlr.values = true := by
  decide +kernel
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2360tll c2360tlr (by decide +kernel) c2360tll_closed c2360tlr_closed
theorem c2360trl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360trl.values = true := by
  decide +kernel
theorem c2360trr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360trr.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2360trl c2360trr (by decide +kernel) c2360trl_closed c2360trr_closed
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 5902701217
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f7ff133f43fdcfc70f10fc4c3100c3c3003c4ff1
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c00fc03f0cf00ccfceff38ccef0c8c0ef33b033
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 8462701217
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0405c8eb2bc0000b2bcaf00aa48000281000b2632f00002d64cbc0000000006012538000180000ac632f00002de4cbc0
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550eafda50001265de540005e57795524a000ea74aa480757950000cbbca040004aef28100012bbde540003197795
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98497153) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c8eaf86e000b265e0f8002d65783e000b795e0f8002caef83e000b595df954928000382000a0001438002b19783e
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x584af265f0161593197c0585e4c65f01603ac997c058318c65f2e6001d64fc058565793f0161795e4fc058498c65f
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014915) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761248937) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1795eb2bc997632e01d65790eb295de3abef26564c9318c6300018000), (unpackWindows 6 3 5 0x5c80aa2a92a4940028000), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98497153) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014915) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761248937) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 11022701217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdffc73f13fc4cfdc3c4c3103c7cf000c3c30ffc03f1
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc0ccfceff3b00f333bf32303bc32fff4c323ccbcce
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 12302701217
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd3fc7ff1f3f43f1c3c7cf1f0c4030f0c0c3103c73f1
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03f0cf3cccc33f0cff33ff3bcce3f3bc0ef0c8c0e333b033
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 16142701217
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f7ff130f70fdcfc70f10fc4c3100c3c3003c4ff1
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0333f3bfcec0fcc0e333bffdcff4ffdf0cbcce
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 17422701217
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd3fc7ff1f3f70f10fc4c3100c3c3003c73f1
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b033c0fcccef33bc32fff4c323038fce
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 18702701217
noncomputable def c2367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c3100c3c3030c40f1
noncomputable def c2367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c2367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2367tll c2367tlr
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f30cfc33ff38ccef338fcec0ccc3f
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2367t⟩
theorem c2367tll_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tll.values = true := by
  decide +kernel
theorem c2367tlr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tlr.values = true := by
  decide +kernel
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2367tll c2367tlr (by decide +kernel) c2367tll_closed c2367tlr_closed
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 21262701217
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cfdcfc70f10fc4ff130c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ccfceff3b03f333bc323038ffd0ff73fdfff7cce
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 22542701217
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdffc73f13fc4cfdf3c70f133c4c3100c3c3003c43f1
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0333f3bfcec0ffc0e333bc323ff7ffd303bcce
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 25102701217
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f7ff1f0f7cfdcfc70f10fc4c3100c3c3003c4ff1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffffcfcf33fcf03fc0ccfceff38ccef0c8c0ef338cf3
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 4622709217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe33f7cfdf0c80f100c3c3030c70f1
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033ffce0f3b3ce3f38033
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 5902709217
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33f7cfdf0c80f100c3c3030c70f1
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf38fceff3b033
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 12302709217
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32303bcf133f7cfd03c70f100c3c3030c4cf1
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3333ccff33ff3b0330f3b3ce3f38333
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 16142709217
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cfdf3f7c3203c70f100c3c3030c4c3d
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfcec3383cecf3bfce
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 17422709217
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcfce0f3b3ceff3bc3233f7cfd03c4030f0c0c31c3c4c0e
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 18702709217
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fffce0f3b3ce3f3b033
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 22542709217
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4ff10fc73f1ffc70f133c4c3100c3c3003c7cf1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff3b033c0fc3cecf38cce303bc0ef338fce
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 25102709217
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3bcfdf0c8c0e03c70f100c3c3030c4cfd
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f33f3bfcec0cf3f3
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 4622717217
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32c3f4cfdf3f40f1c3c7c3000c0c3030c40fd
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf003c3cfcf3f3f33fcf033033b0ce0fcfff3
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 5902717217
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33f7cfdf0c80f100c3c3030c70f1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfc0cc00f033c3cf
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 11022717217
noncomputable def c2381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c3c3033c0ff0
noncomputable def c2381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff7c320ccb3fd33f7cfd0ff4ffd
noncomputable def c2381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2381tll c2381tlr
noncomputable def c2381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3b03303cf30efcc8c0e0c38f0e
noncomputable def c2381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcfccff3ffcf0cf
noncomputable def c2381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2381trl c2381trr
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2381t⟩
theorem c2381tll_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tll.values = true := by
  decide +kernel
theorem c2381tlr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tlr.values = true := by
  decide +kernel
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2381tll c2381tlr (by decide +kernel) c2381tll_closed c2381tlr_closed
theorem c2381trl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381trl.values = true := by
  decide +kernel
theorem c2381trr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381trr.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2381trl c2381trr (by decide +kernel) c2381trl_closed c2381trr_closed
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 17422717217
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c3030c70f1
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03f333bccec0cc3ff
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 18702717217
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0cfc33f0ffcff
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 22542717217
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c3c3030c70f1
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3fc7ff133f43fd
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcec0cfcce303bc0e3338fce
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff3c0fc3ff
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 783413257
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3c3300cfcc000c0c30330ccc0c3000c3030f0c0f30
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31ff3003130c43cccf30ccc03330ccf330fcc
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cdcc34f0dc33700d3037cf1c3c4cf1003430d
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f33c3bf0ec0cfcf2303bf32f0c8f3233cbc0e
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 4623365297
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfc323fc7ff100c8c0e
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 783373337
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281002d1a715b0ac4800028100014e2b3600561e34e4c015918d393000b1e9c56c2b2678c68f0002c69cdb02b2603c68f005600f4e2400000000600ac48007a14000a7a736c0ac9c631a3c
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1587a726ac056469c9ab000b4e299999379e318d264df18c6348056000048364de001e3498928000382000a0001838ac99e347f100014e6ec54ac980f47f12b2718d1fc593780f18d2
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 118854273) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11a70f4e46343c6803d23189e3101e34e280038000), (unpackWindows 5 3 5 0x1593015856240028000), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 118854273) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 783381337
noncomputable def c2388tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xa58a0074543c6cc4c01d465c000051d48a13000058745464a242961d1519280162801d150f1371c0001d4140053001d48890f7890001d4140000000000c0053090001d4143137000075050a3de00752224
noncomputable def c2388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6cc4c0007711406cc1d46644d6cc4c00007074c4dc00001c1d3242948a158f5371c000005010000000031404f7890000050190a3c752285e05309000005013137000001404000052285615
noncomputable def c2388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216449179523440) c2388tll c2388tlr
noncomputable def c2388trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3091400001c09e2450000070290a5875222a14058a00750f892962801d43e25b32400750a656cc4c75196dc4000045465b594db3075199134c90a0001cf513242915196d6400161d488a85
noncomputable def c2388trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1b3001d14d4ca6cc00745353005300000240ca3de000009034db3000074d4cc4db00750c660006c7454319a428f00001e1e71c1400001c08000500000c0e58a3c0007454a429b1d150c66
noncomputable def c2388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 341969591076610) c2388trl c2388trr
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183395594691661) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1d48874540075001d10001c0000), (unpackWindows 22 3 6 0x6cc90a3de4dc70c4dc3136e429b0006e429600059b31390a3d36cc29b3006cc00530c90a29628058a3de245309000140000), c2388t⟩
theorem c2388tll_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tll.values = true := by
  decide +kernel
theorem c2388tlr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tlr.values = true := by
  decide +kernel
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216449179523440) c2388tll c2388tlr (by decide +kernel) c2388tll_closed c2388tlr_closed
theorem c2388trl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388trl.values = true := by
  decide +kernel
theorem c2388trr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388trr.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 341969591076610) c2388trl c2388trr (by decide +kernel) c2388trl_closed c2388trr_closed
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183395594691661) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 783389337
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100010c5e4554f69e18bd02a920000a05b448000281015403c3091eda00f0c2400000000600aa480078146d12001e0500029e18ba8
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12500f07e37c9403c1f8d4f91e1855e0154000120deda0000483000a00014394f68000a1e929e001db054928000382a24a0000e080091e1855e
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518934452533) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3003c00038000), (unpackWindows 12 3 5 0x7b68a7c8009494f53daf92812500aa6d1255240028000), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518934452533) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 783413337
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca040562acab4c0158eb2ad30ac48000281015803bac90002d956ab0000000006000005ab01802b12001dc500029dd6ab0
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158eb5670c002dab060e0158000120c0562ad59c32b26775955589280003820000ab560540003ad58152b276559554002800060e
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90190465) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xeeb595675aaab56d5800ee7594ab280038000), (unpackWindows 4 3 5 0x15856240028000), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90190465) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 783421337
noncomputable def c2391tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x4cf79b00745150f133de6c74514543c00000565452484c000053000075242400000500752484c133de6c00074543c00000085c6545050014c2400001d4140000008566545050000001c654503000000000000000c000000016654503000000009216540c00000001492165414
noncomputable def c2391tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x14c4cf1d152485e053133d1454921783133de51145491b0c4cf7874515246c3133de45145491b0c4cf7995115246c00014c299514913133de6dc6544543c00531390a65450f133de6ca6544543c4cf79b51145150f133de6d95114543c4cf79b59951150f0c4cf7801d15246c
noncomputable def c2391tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1386518046781494332) c2391tlll c2391tllr
noncomputable def c2391tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x531345492158f400053149215a64d0000059215a68cc40000007524856150000005149215854000016485c9a331000000859503140400000000000c5010000006545031404000016485c6548c14c4cf524299523000001648566548c0053090000001404000001492158501
noncomputable def c2391tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x133de6c745490a854cf79b4515242a1453133d490a9a3793133de45490a99b4c4cf7945242a66d4cf79b0075242a14014c4d152485c650053135149217194014c4e485c64f510053135242993d44014c4e485664f510053131d49217194c4cf7875242a66d
noncomputable def c2391tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 91347815441997) c2391tlrl c2391tlrr
noncomputable def c2391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 374137230836965752) c2391tll c2391tlr
noncomputable def c2391trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x52995143038000015665450c0e14c2450000001c0933de6d665450f914cf79b7195143e44000014000000c0e4cf79b6544543e4533de6d145150f914cf79b5114543e4533de6c01d150f914cf79b6545242a1533de6c000750f914cf79b1d14543e4533de6ca65450f91
noncomputable def c2391trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x3de6cf8566544548f79b3e1719511523de6cf7195114548f79b3ca654451523de6cf5995114548f79b3e4299511523de6cf5114514548f79b3c7451451523de6cf4514514548f79b3c0007451520000059216543038f79b3c00001d1523de6cf0074514548f79b3d951145152
noncomputable def c2391trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1496347642894) c2391trll c2391trlr
noncomputable def c2391trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x14c000000240cc4cf7801d491b2b0001635248566668c4cf8d15242999a3133e351490a666800058d49217199a14c4cf52485c799853133d452429e6614c4cf524856799853133c752429e66000005454921656800001545248595a14c4cf45490a7998c4cf8c75242999a
noncomputable def c2391trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc4cf79152485b733133de5149216dccc4cf79452485b5b3133de1d49216d6cc4cf79152485b5b3133de1d49216dcc00053215995135300014c85c6544d4cc4cf79951491b2b3133de4515246cacc4cf79445491b2b00014c90a6544d4c000531492165353
noncomputable def c2391trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 886355387040209707) c2391trrl c2391trrr
noncomputable def c2391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1405834778970) c2391trl c2391trr
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1386518059669850757) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 41 4 6 0x6545245115244515241d15240075245149214549211d492152485c52485992171992159952429952485692165485c65485665490a6547195145995142995146544545114544514541d14540074540001d47195115995112995116544515114514514511d14510074510001d151490a45490a1d490a000007000000), (unpackWindows 8 4 6 0x3133de4cf79b00531314c4cf00014c005309000005000000), c2391t⟩
theorem c2391tlll_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tlll.values = true := by
  decide +kernel
theorem c2391tllr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tllr.values = true := by
  decide +kernel
theorem c2391tll_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1386518046781494332) c2391tlll c2391tllr (by decide +kernel) c2391tlll_closed c2391tllr_closed
theorem c2391tlrl_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tlrl.values = true := by
  decide +kernel
theorem c2391tlrr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tlrr.values = true := by
  decide +kernel
theorem c2391tlr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 91347815441997) c2391tlrl c2391tlrr (by decide +kernel) c2391tlrl_closed c2391tlrr_closed
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 374137230836965752) c2391tll c2391tlr (by decide +kernel) c2391tll_closed c2391tlr_closed
theorem c2391trll_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391trll.values = true := by
  decide +kernel
theorem c2391trlr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391trlr.values = true := by
  decide +kernel
theorem c2391trl_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1496347642894) c2391trll c2391trlr (by decide +kernel) c2391trll_closed c2391trlr_closed
theorem c2391trrl_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391trrl.values = true := by
  decide +kernel
theorem c2391trrr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391trrr.values = true := by
  decide +kernel
theorem c2391trr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 886355387040209707) c2391trrl c2391trrr (by decide +kernel) c2391trrl_closed c2391trrr_closed
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1405834778970) c2391trl c2391trr (by decide +kernel) c2391trl_closed c2391trr_closed
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 3) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1386518059669850757) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
